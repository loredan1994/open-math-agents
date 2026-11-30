import ParityRootWeight
namespace HannaSomos.ParityCriterion
open HannaSomos.ParityTail HannaSomos.ParityAggregate HannaSomos.ParityDigits

private theorem four : (4 : ZMod 4)=0 := by decide
private theorem doubled (x : ZMod 4) : (2*x)+(2*x)=0 := by linear_combination x*four

theorem half_sum_q {q : ℕ} (hq : 3 ≤ q) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤2*q+2 → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<2*q+2, u (2*q+2+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<2*q+2 → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (2*q+2), (u (j+1)+u (4*q+4-(j+1))+
          2*u (j+1)*u (4*q+4-(j+1)))) = 1 + weight q + 2 + 2*(ones q : ZMod 4) := by
  let M := 4*q+6
  let W := fun d => u (4*q+4-2*d)
  let V := fun d => u (4*q+4-2*d-1)
  let R := fun d => 2*W d
  let T := fun d => 2*V d
  let C := fun d => (T (2*d)+T (2*d+1))+R (2*d+2)
  have wt (d : ℕ) (dlarge : q<d) : W d = if d=2*q+1 then 2 else 0 := by
    dsimp [W];split_ifs with edge
    · rw [show 4*q+4-2*d=2 by omega,u2];decide
    · by_cases far : 2*q+1<d
      · rw [show 4*q+4-2*d=0 by omega,u0]
      · exact low _ (by omega) (by omega)
  have vs (d : ℕ) (dlarge : 2*q+1<d) : V d=0 := by
    dsimp [V];rw [show 4*q+4-2*d-1=0 by omega,u0]
  have rfar (d : ℕ) (lim : q<d) : R d=0 := by
    dsimp [R]; rw [wt d lim];split_ifs <;> decide
  have Wsup : bounded M W := by
    intro d hd;dsimp [M] at hd;rw [wt d (by omega),if_neg (by omega)]
  have Rsup : bounded M R := by intro d hd;dsimp [M] at hd;exact rfar d (by omega)
  have Tsup : bounded M T := by intro d hd;dsimp [M] at hd;simp [T,vs d (by omega)]
  have Cfar (d : ℕ) (lim : q<d) : C d=0 := by
    simp [C,T,vs (2*d) (by omega),vs (2*d+1) (by omega),rfar (2*d+2) (by omega)]
  have Csup : bounded M C := by intro d hd;dsimp [M] at hd;exact Cfar d (by omega)
  have Ctwo (d : ℕ) : C d+C d=0 := by
    dsimp [C,R,T];linear_combination (V (2*d)+V (2*d+1)+W (2*d+2))*four
  have recW (d : ℕ) (hd : 0<d) : W d+W (2*d)+W (2*d+1)=
      (if d=q then 1 else 0)+(if d=2*q+1 then 2 else 0)+C d := by
    by_cases lim : d≤q
    · have e := HannaSomos.ParityWeighted.weighted_branch u G u0 u1 u2 low G0 upper corr hd lim
      change W d+W (2*d)+W (2*d+1)=(if d=q then 1 else 0)+2*(V (2*d)+V (2*d+1)+W (2*d+2)) at e
      rw [if_neg (by omega : d≠2*q+1),add_zero,e]
      dsimp [C,R,T];ring
    · rw [wt d (by omega),wt (2*d) (by omega),wt (2*d+1) (by omega),
        if_neg (by omega : 2*d≠2*q+1),if_neg (by omega : 2*d+1≠2*q+1),
        if_neg (by omega : d≠q),Cfar d (by omega)];ring
  have recR (d : ℕ) (hd : 0<d) : R d=R (2*d)+R (2*d+1)+(if d=q then 2 else 0) := by
    have e := recW d hd
    have ce := Ctwo d
    dsimp [R]
    split_ifs at e ⊢ <;> first | omega | linear_combination 2*e+ce-(W (2*d)+W (2*d+1))*four |
      linear_combination 2*e+ce+(1-W (2*d)-W (2*d+1))*four
  have recT (j : ℕ) (hj : 0<j) : T j=(R (2*j+1)+R (2*j+2))+
      (if j=q then 2 else 0)+(if j=2*q+1 then 2 else 0) := by
    by_cases lim : j≤2*q+1
    · have e := HannaSomos.ParityWeighted.odd_branch hq u G u0 u1 u2 low G0 upper corr hj lim
      change 2*V j=2*(W (2*j+1)+W (2*j+2)+(if j=q then 1 else 0)+(if j=2*q+1 then 1 else 0)) at e
      dsimp [T,R];rw [e];split_ifs <;> ring
    · rw [rfar _ (by omega),rfar _ (by omega),if_neg (by omega : j≠q),
        if_neg (by omega : j≠2*q+1)]
      simp [T,vs j (by omega)]
  have ev := HannaSomos.ParityRootWeight.eval (M:=M) (q:=q) (by omega) (by dsimp [M];omega)
    W C Wsup Csup Ctwo recW
  have co := HannaSomos.ParityCorrection.total (M:=M) (q:=q) (by omega) (by dsimp [M];omega)
    R T Rsup Tsup (fun d => doubled (W d)) recT
  have dig := HannaSomos.ParityDigits.count (M:=M) (q:=q) (by omega) (by dsimp [M];omega) R Rsup recR
  change tail M C 1+T 1=_ at co
  have num := HannaSomos.ParityNumerator.half_num (h:=2*q+2) (by omega) u G u0 u1 u2 low G0 upper corr
  rw [show 2*(2*q+2)=4*q+4 by omega] at num
  change _=1+W 1-T 1 at num
  linear_combination num+ev+co+dig-(V 1)*four

theorem half_sum {k : ℕ} (hk : 2 ≤ k) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤8*k → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<8*k, u (8*k+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<8*k → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (8*k), (u (j+1)+u (16*k-(j+1))+
          2*u (j+1)*u (16*k-(j+1)))) = 1 + weight (4*k-1) + 2 + 2*(ones (4*k-1) : ZMod 4) := by
  have order : 2*(4*k-1)+2=8*k := by omega
  have full : 4*(4*k-1)+4=16*k := by omega
  simpa only [order,full] using half_sum_q (q:=4*k-1) (by omega) u G u0 u1 u2
    (by rwa [order]) G0 (by rwa [order]) (by rwa [order])

private theorem family_value (r : ℕ) :
    let q := 4*(7*2^r)-1
    1 + weight q + 2 + 2*(ones q : ZMod 4)=2 := by
  dsimp only
  induction r with
  | zero =>
    change 1+weight 27+2+2*(ones 27 : ZMod 4)=2
    have eq : ones 27=3 := by
      rw [ones,ones,ones,ones,ones]
      decide
    rw [eq]
    decide
  | succ r ih =>
    let d := 4*(7*2^r)-1
    have hp : 0<2^r := Nat.two_pow_pos r
    have pos : 0<d := by dsimp [d];omega
    have e : 4*(7*2^(r+1))-1=2*d+1 := by dsimp [d];rw [pow_succ];omega
    rw [e, (weights d pos).2,(ones_children d pos).2, Nat.cast_add,Nat.cast_one]
    change 1+weight d+2+2*(ones d : ZMod 4)=2 at ih
    linear_combination ih - HannaSomos.ParityRootWeight.weight_twice d

theorem half_sum_family (r : ℕ) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤8*(7*2^r) → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<8*(7*2^r), u (8*(7*2^r)+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<8*(7*2^r) → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (8*(7*2^r)), (u (j+1)+u (16*(7*2^r)-(j+1))+
          2*u (j+1)*u (16*(7*2^r)-(j+1)))) = 2 := by
  exact (half_sum (k:=7*2^r) (by have := Nat.two_pow_pos r;omega)
    u G u0 u1 u2 low G0 upper corr).trans (family_value r)

#print axioms half_sum_family
#print axioms half_sum_q
end HannaSomos.ParityCriterion
