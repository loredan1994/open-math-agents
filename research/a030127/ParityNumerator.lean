import ParityBlock

/-! Finite sums in the first numerator after division of block differences by 2.
This is the modulo-four step in the modulo-eight computation. -/
namespace HannaSomos.ParityNumerator

private theorem four : (4 : ZMod 4)=0 := by decide

private theorem sum_impulse (G : ℕ → ZMod 4) (G0 : G 0=0) (k : ℕ) :
    (∑ i ∈ Finset.range (k+2), (G i + G (i-1) + 2*G (i-2))) =
        G (k+1) + 2*G k := by
  induction k with
  | zero => simp [Finset.sum_range_succ,G0]
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega, Finset.sum_range_succ, ih]
    simp only [show k+2-1=k+1 by omega,show k+2-2=k by omega]
    linear_combination G k * four

theorem front_sum (u : ℕ → ZMod 4) {h : ℕ} (large : 4≤h)
    (u0 : u 0=0) (u1 : u 1 = -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t<h → u t=0) : ∑ i ∈ Finset.range h, u i=1 := by
  have hh : h=3+(h-3) := by omega
  conv_lhs => rw [hh,Finset.sum_range_add]
  have z : (∑ i ∈ Finset.range (h-3), u (3+i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    exact low _ (by omega) (by omega)
  rw [z]
  simp [Finset.sum_range_succ,u0,u1,u2]
  decide

/-- The halved upper-block impulse sum collapses to its last two inputs. -/
theorem total_block {h : ℕ} (large : 8≤h) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1 = -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤h → u t=0) (G0 : G 0=0)
    (upper : ∀ s<h, u (h+s)=G s + G (s-1) + 2*G (s-2)) :
    ∑ i ∈ Finset.range (2*h), u i = 1 + G (h-1) + 2*G (h-2) := by
  rw [two_mul,Finset.sum_range_add,front_sum u (by omega) u0 u1 u2 (fun t l r => low t l r.le),
    Finset.sum_congr rfl (fun i hi => upper i (Finset.mem_range.mp hi))]
  have ih := sum_impulse G G0 (h-2)
  rw [show h-2+2=h by omega,show h-2+1=h-1 by omega] at ih
  rw [ih]; ring

/-- Abstract numerator formula in Z/4 after writing every odd positive-index
block entry as 1+2u. The two boundary inputs in G are evaluated directly. -/
theorem half_num {h : ℕ} (large : 8≤h) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1 = -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤h → u t=0) (G0 : G 0=0)
    (upper : ∀ s<h, u (h+s)=G s + G (s-1) + 2*G (s-2))
    (correction : ∀ s, 0<s → s<h → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range h, (u (j+1)+u (2*h-(j+1)) + 2*u (j+1)*u (2*h-(j+1)))) =
      1+u (2*h-2)-2*u (2*h-3) := by
  have linear : (∑ j ∈ Finset.range h, (u (j+1)+u (2*h-(j+1)))) =
      ∑ i ∈ Finset.range (2*h), u i := by
    rw [Finset.sum_add_distrib,two_mul,Finset.sum_range_add]
    have a := Finset.sum_range_succ' u h
    rw [Finset.sum_range_succ,u0,low h (by omega) le_rfl] at a
    simp only [add_zero] at a
    rw [←a,←Finset.sum_range_reflect (fun i => u (h+h-(i+1)))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    congr 1
    omega
  have cross : (∑ j ∈ Finset.range h, 2*u (j+1)*u (2*h-(j+1))) = -2*u (2*h-1) := by
    rw [Finset.sum_eq_single 0]
    · simp [u1]
    · intro b hb b0
      have := Finset.mem_range.mp hb
      by_cases b1 : b=1
      · subst b
        rw [show 1+1=2 from rfl,u2]
        linear_combination -u (2*h-(1+1)) * four
      · rw [low (b+1) (by omega) (by omega)]; ring
    · simp [show 0<h by omega]
  rw [Finset.sum_add_distrib,linear,cross,total_block large u G u0 u1 u2 low G0 upper]
  have last := upper (h-1) (by omega)
  rw [show h+(h-1)=2*h-1 by omega,show h-1-1=h-2 by omega, show h-1-2=h-3 by omega] at last
  rw [last]
  have g1 := correction (h-1) (by omega) (by omega)
  rw [low (h-1) (by omega) (by omega), show 2*(h-1)=2*h-2 by omega,
    show 2*h-2-1=2*h-3 by omega] at g1
  rw [g1]
  linear_combination (-G (h-3)+u (2*h-3)) * four

#print axioms half_num
end HannaSomos.ParityNumerator
