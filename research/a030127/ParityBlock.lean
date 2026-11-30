import Mathlib

/-! Expansion of the Somos first block for even order, in any commutative ring.
The initial geometric block and its expansion are used by Hernandez Juan (2026).
-/
namespace HannaSomos.ParityBlock
variable {R : Type*} [CommRing R]

private theorem sum_cut {f : ℕ → R} {h s : ℕ} (hs : s<h) :
    (∑ i ∈ Finset.range h, if i ≤ s then f i else 0) = ∑ i ∈ Finset.range (s+1), f i := by
  have eq : h=(s+1)+(h-(s+1)) := by omega
  conv_lhs => rw [eq,Finset.sum_range_add]
  have lhs : (∑ i ∈ Finset.range (s+1), if i ≤ s then f i else 0)=∑ i ∈ Finset.range (s+1), f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
  rw [lhs]
  simp [show ∀ x : ℕ, ¬ s+1+x ≤ s by intro; omega]

theorem lower_geometric {h : ℕ} (b c : ℕ → R)
    (init : ∀ i<2*h, b i=1) (shift : ∀ i, b (2*h+i)=1+c i)
    (rec : ∀ t<2*h, b (2*h+t) = ∑ j ∈ Finset.range h, b (2*h+t-(j+1))*b (t+(j+1))) :
    ∀ t<h, c t = ((h : R)-1)*2^t := by
  have ex (t : ℕ) (ht : t<h) : c t = (h : R)-1 + ∑ i ∈ Finset.range t, c i := by
    have eq := rec t (by omega)
    rw [shift] at eq
    have terms (j : ℕ) (hj : j ∈ Finset.range h) :
        b (2*h+t-(j+1))*b (t+(j+1))=1+(if j<t then c (t-1-j) else 0) := by
      have ub := Finset.mem_range.mp hj
      rw [init (t+(j+1)) (by omega),mul_one]
      split_ifs with lt
      · rw [show 2*h+t-(j+1)=2*h+(t-1-j) by omega,shift]
      · rw [init _ (by omega),add_zero]
    have cutoff : (∑ j ∈ Finset.range h, if j<t then c (t-1-j) else 0) = ∑ j ∈ Finset.range t, c j := by
      cases t with
      | zero => simp
      | succ u =>
        simp only [Nat.lt_succ_iff]
        rw [sum_cut (f:=fun j => c (u+1-1-j)) (by omega : u<h)]
        exact Finset.sum_range_reflect c (u+1)
    rw [Finset.sum_congr rfl terms,Finset.sum_add_distrib,cutoff] at eq
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at eq
    linear_combination eq
  intro t
  induction t with
  | zero => intro ht; simp [ex 0 ht]
  | succ t ih =>
    intro ht
    have curr := ex t (by omega)
    have prev := ih (by omega)
    rw [ex _ ht,Finset.sum_range_succ,pow_succ]; linear_combination -curr+2*prev

#print axioms lower_geometric

theorem upper_expansion {h : ℕ} (b c : ℕ → R)
    (init : ∀ i<2*h, b i=1) (shift : ∀ i, b (2*h+i)=1+c i)
    (rec : ∀ t<2*h, b (2*h+t) = ∑ j ∈ Finset.range h, b (2*h+t-(j+1))*b (t+(j+1)))
    (s : ℕ) (hs : s<h) :
    c (h+s) = ((h : R)-1) + (∑ i ∈ Finset.range (h+s), c i) + c s
      + ∑ i ∈ Finset.range (s+1), c i * c (2*s-i) := by
  have eq := rec (h+s) (by omega)
  rw [shift,←Finset.sum_range_reflect] at eq
  have terms (i : ℕ) (hi : i∈Finset.range h) :
      b (2*h+(h+s)-(h-1-i+1))*b (h+s+(h-1-i+1)) =
      1 + c (s+i) + (if i ≤ s then c (s-i) else 0) +
        (if i ≤ s then c (s-i)*c (s+i) else 0) := by
    have bound := Finset.mem_range.mp hi
    rw [show 2*h+(h+s)-(h-1-i+1)=2*h+(s+i) by omega,shift]
    by_cases small : i ≤ s
    · rw [show h+s+(h-1-i+1)=2*h+(s-i) by omega,shift,if_pos small,if_pos small]
      ring
    · rw [init _ (by omega),if_neg small,if_neg small]; ring
  rw [Finset.sum_congr rfl terms,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,sum_cut (f:=fun i => c (s-i)) hs,
    sum_cut (f:=fun i => c (s-i)*c (s+i)) hs] at eq
  have single : (∑ i ∈ Finset.range (s+1), c (s-i))=∑ i ∈ Finset.range (s+1), c i := by
    simpa using Finset.sum_range_reflect c (s+1)
  have cross : (∑ i ∈ Finset.range (s+1), c (s-i)*c (s+i)) =
      ∑ i ∈ Finset.range (s+1), c i * c (2*s-i) := by
    rw [←Finset.sum_range_reflect (fun i => c (s-i)*c (s+i))]
    apply Finset.sum_congr rfl
    intro i hi
    have lim := Finset.mem_range.mp hi
    congr 2 <;> omega
  rw [single,cross,Finset.sum_range_succ] at eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at eq
  rw [Nat.add_comm h s,Finset.sum_range_add]
  rw [Nat.add_comm h s] at eq
  linear_combination eq

#print axioms upper_expansion
end HannaSomos.ParityBlock
