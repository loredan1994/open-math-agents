import ParityNumerator

/-! Weighted binary recurrence for the halved first-block differences. -/
namespace HannaSomos.ParityWeighted
private theorem four : (4 : ZMod 4)=0 := by decide

theorem weighted_branch {q : ℕ} (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤2*q+2 → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<2*q+2, u (2*q+2+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<2*q+2 → G s=u s-u (2*s)-2*u (2*s-1))
    {d : ℕ} (lo : 0<d) (hi : d≤q) :
    let W := fun k => u (4*q+4-2*k)
    let V := fun k => u (4*q+4-2*k-1)
    W d + W (2*d) + W (2*d+1) =
       (if d=q then 1 else 0) + 2*(V (2*d)+V (2*d+1)+W (2*d+2)) := by
  dsimp only
  let s := 2*q+2-2*d
  have hs : s < 2*q+2 := by dsimp [s]; omega
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have full (k : ℕ) (ub : k<2*q+2) : G k=u k-u (2*k)-2*u (2*k-1) := by
    by_cases kz : k=0
    · subst k; simp [G0,u0]
    · exact corr k (by omega) ub
  have start := upper s hs
  rw [full s hs,full (s-1) (by omega),full (s-2) (by omega)] at start
  have src : u s+u (s-1)+2*u (s-2) = if d=q then 1 else 0 := by
    by_cases deq : d=q
    · have eq : s=2 := by dsimp [s];omega
      rw [if_pos deq,eq]; norm_num [u0,u1,u2]; decide
    rw [if_neg deq]
    have ge : 4 ≤ s := by dsimp [s];omega
    rw [low s (by omega) hs.le,low (s-1) (by omega) (by omega)]
    by_cases se : s=4
    · rw [se]; norm_num [u2]; decide
    · rw [low (s-2) (by omega) (by omega)]; ring
  rw [←src]
  have eqs :
      2*q+2+s=4*q+4-2*d ∧
      2*s=4*q+4-2*(2*d) ∧
      2*(s-1)=4*q+4-2*(2*d+1) ∧
      2*(s-2)=4*q+4-2*(2*d+2) := by
    dsimp [s]; omega
  obtain ⟨e0,e1,e2,e3⟩ := eqs
  rw [←e0,←e1,←e2,←e3,start]
  linear_combination -(u (2*(s-1)-1)+u (2*s-1)+u (2*(s-2)-1)+u (2*(s-2))) * four

theorem odd_branch {q : ℕ} (hq : 3 ≤ q) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤2*q+2 → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<2*q+2, u (2*q+2+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<2*q+2 → G s=u s-u (2*s)-2*u (2*s-1))
    {j : ℕ} (lo : 0<j) (hi : j≤2*q+1) :
    let W := fun k => u (4*q+4-2*k)
    let V := fun k => u (4*q+4-2*k-1)
    2*V j = 2*(W (2*j+1)+W (2*j+2)+(if j=q then 1 else 0)+(if j=2*q+1 then 1 else 0)) := by
  dsimp only
  have full (k : ℕ) (ub : k<2*q+2) : G k=u k-u (2*k)-2*u (2*k-1) := by
    by_cases kz : k=0
    · subst k; simp [G0,u0]
    · exact corr k (by omega) ub
  by_cases inTree : j≤q
  · let s := 2*q+1-2*j
    have hs : s<2*q+2 := by dsimp [s];omega
    have hpos : 0<s := by dsimp [s];omega
    have src : 2*(u s+u (s-1)) = 2*(if j=q then 1 else 0) := by
      by_cases jeq : j=q
      · have eq : s=1 := by dsimp [s];omega
        rw [if_pos jeq,eq]; norm_num [u0,u1]; decide
      rw [if_neg jeq]
      have ge : 3 ≤ s := by dsimp [s];omega
      rw [low s ge hs.le]
      by_cases se : s=3
      · rw [se];norm_num [u2];decide
      · rw [low (s-1) (by omega) (by omega)];ring
    have start := upper s hs
    rw [full s hs,full (s-1) (by omega)] at start
    rw [show 4*q+4-2*j-1=2*q+2+s by dsimp [s];omega,
      show 4*q+4-2*(2*j+1)=2*s by dsimp [s];omega,
      show 4*q+4-2*(2*j+2)=2*(s-1) by dsimp [s];omega,
      if_neg (by omega : j≠2*q+1),start]
    linear_combination src + (G (s-2)-u (2*s)-u (2*s-1)-u (2*(s-1))-u (2*(s-1)-1))*four
  · rw [show 4*q+4-2*(2*j+1)=0 by omega,show 4*q+4-2*(2*j+2)=0 by omega,u0,
      if_neg (by omega : j≠q)]
    by_cases jeq : j=2*q+1
    · rw [if_pos jeq,show 4*q+4-2*j-1=1 by omega,u1];decide
    · rw [if_neg jeq, low _ (by omega) (by omega)];ring

#print axioms odd_branch
#print axioms weighted_branch
end HannaSomos.ParityWeighted
