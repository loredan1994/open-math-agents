import Obstruction
namespace HannaSomos.Residue

private theorem middle {n h : ℕ} (near : 2*h ≤ n) (hh : 0 < h) (h3 : (h : ZMod 3) = 0) (s : ℕ → ZMod 3)
    (init : ∀ i < n, s i = 1)
    (rec : ∀ t ≤ h, s (n+t) = ∑ j ∈ Finset.range h,
      s (n+t-(j+1)) * s (t+(j+1))) :
    ∀ t ≤ h, s (n+t) = if t%2=0 then 0 else -1 := by
  have base : s (n) = 0 := by
    have hb := rec 0 (by omega)
    simp only [Nat.add_zero, Nat.zero_add] at hb
    calc
      s (n) = ∑ i ∈ Finset.range h, (1 : ZMod 3) := by
        rw [hb]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [init _ (by omega), init _ (by omega), one_mul]
      _ = 0 := by simpa using h3
  have lin (t : ℕ) (ht : t ≤ h) : s (n+t) = ∑ j ∈ Finset.range h, s (n+t-(j+1)) := by
    rw [rec t ht]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases hb : t+(j+1)<n
    · rw [init _ hb, mul_one]
    · rw [show n+t-(j+1)=n by omega, base, zero_mul]
  have step (t : ℕ) (ht : t<h) : s (n+(t+1)) = 2*s (n+t)-1 := by
    have prev := lin t (by omega)
    have next := lin (t+1) (by omega)
    have lengthEq : h=h-1+1 := by omega
    rw [show Finset.range h=Finset.range (h-1+1) by rw [← lengthEq], Finset.sum_range_succ] at prev
    rw [show Finset.range h=Finset.range (h-1+1) by rw [← lengthEq], Finset.sum_range_succ'] at next
    rw [init (n+t-(h-1+1)) (by omega)] at prev
    simp only [show n+(t+1)-(0+1)=n+t by omega,
      show ∀j:ℕ,n+(t+1)-(j+1+1)=n+t-(j+1) by intro;omega] at next
    linear_combination next-prev
  intro t
  induction t with
  | zero => intro;simpa using base
  | succ t ih =>
    intro ht
    rw [step t (by omega), ih (by omega)]
    split_ifs <;> first | omega | decide


private theorem odd_pair (k : ℕ) (tail front : ℕ → ZMod 3)
    (he : ∀ i ≤ k, front (2*i)=0) (ho : ∀ i ≤ k, front (2*i+1) = -1)
    (hz : tail 0 = ∑ j ∈ Finset.range (2*k+1), tail (j+1)*front j) :
    ∑ j ∈ Finset.range (2*k+1), tail j*front (j+1) = 0 := by
  rw [Finset.sum_range_succ] at hz
  rw [he k le_rfl, mul_zero, add_zero] at hz
  rw [Finset.sum_range_succ, HannaSomosShift.shifted_pair tail front he (fun i hi => ho i hi.le) hz,
    ho k le_rfl]
  ring

theorem numerator_mod_three {n h : ℕ} (hh : 0<h) (hn : 2*h ≤ n) (hn' : n ≤ 2*h+1)
    (h3 : (h:ZMod 3)=0) (s : ℕ → ZMod 3)
    (init : ∀ i < n, s i=1)
    (rec : ∀ m, n ≤ m → m < 2*n → s m = ∑ j ∈ Finset.range h, s (m-(j+1))*s (m-n+(j+1))) :
    ∑ j ∈ Finset.range h, s (2*n-(j+1))*s (n+(j+1)) =
      if h%2=0 ∧ n=2*h then -1 else 0 := by
  have hm : ∀ t ≤ h, s (n+t) = if t%2=0 then 0 else -1 := by
    apply middle hn hh h3 s init
    intro t ht
    simpa only [Nat.add_sub_cancel_left] using rec (n+t) (by omega) (by omega)
  let tail := fun j => s (2*n-1-j)
  let front := fun j => s (n+j)
  have hz : tail 0 = ∑ j ∈ Finset.range h, tail (j+1)*front j := by
    have eq := rec (2*n-1) (by omega) (by omega)
    simpa only [tail,front,Nat.sub_zero, show ∀ j : ℕ, 2*n-1-n+(j+1)=n+j by intro;omega] using eq
  change _ = _
  have same : (∑ j ∈ Finset.range h, s (2*n-(j+1))*s (n+(j+1))) =
      ∑ j ∈ Finset.range h, tail j*front (j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [tail,front, show 2*n-1-j=2*n-(j+1) by omega]
  rw [same]
  by_cases even : h%2=0
  · obtain ⟨k,hk⟩ : ∃ k, h=2*k := ⟨h/2,by omega⟩
    subst h
    have ev (i : ℕ) (hi : i ≤ k) : front (2*i)=0 := by simp [front,hm (2*i) (by omega)]
    have od (i : ℕ) (hi : i < k) : front (2*i+1) = -1 := by simp [front,hm (2*i+1) (by omega)]
    rw [HannaSomosShift.shifted_pair tail front ev od hz]
    have idx : 2*n-1-2*k = n+(n-1-2*k) := by omega
    change s (2*n-1-2*k)=_
    rw [idx,hm _ (by omega)]
    split_ifs <;> first | rfl | omega
  · obtain ⟨k,hk⟩ : ∃ k, h=2*k+1 := ⟨h/2,by omega⟩
    subst h
    have ev (i : ℕ) (hi : i ≤ k) : front (2*i)=0 := by simp [front,hm (2*i) (by omega)]
    have od (i : ℕ) (hi : i ≤ k) : front (2*i+1) = -1 := by simp [front,hm (2*i+1) (by omega)]
    rw [odd_pair k tail front ev od hz,if_neg (by omega)]
#print axioms numerator_mod_three
end HannaSomos.Residue
