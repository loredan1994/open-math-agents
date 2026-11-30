import Mathlib
namespace Reachable.Convolution
open Polynomial
open scoped Polynomial

/-- Substituting a large enough base packs all coefficients in a single natural. -/
theorem digit {B : ℕ} (hB : 0 < B) (k : ℕ) (f : ℕ[X]) (h : ∀ j, f.coeff j < B) :
    (f.eval B / B^k) % B = f.coeff k := by
  have peel (g : ℕ[X]) : g.eval B = g.coeff 0 + B * g.divX.eval B := by
    have eq := congrArg (Polynomial.eval B) (divX_mul_X_add g)
    simpa only [eval_add,eval_mul,eval_X,eval_C,add_comm,mul_comm] using eq.symm
  induction k generalizing f with
  | zero => simpa [peel f, Nat.mod_eq_of_lt (h 0)]
  | succ k ih =>
    have div : f.eval B / B = f.divX.eval B := by
      rw [peel, Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (h 0),zero_add]
    rw [pow_succ',← Nat.div_div_eq_div_mul,div,ih f.divX (by simpa [coeff_divX] using fun j => h (j+1)),coeff_divX]

noncomputable def poly (a : Finset ℕ) : ℕ[X] := ∑ i ∈ a, X^i

theorem poly_coeff (a : Finset ℕ) (k : ℕ) : (poly a).coeff k = if k ∈ a then 1 else 0 := by
  simp [poly,finsetSum_coeff,coeff_X_pow]

theorem product_coeff (a b : Finset ℕ) (k : ℕ) :
    (poly a * poly b).coeff k = (a.filter fun i => i ≤ k ∧ k-i ∈ b).card := by
  classical
  rw [show poly a = ∑ i ∈ a, (X : ℕ[X])^i from rfl, Finset.sum_mul,finsetSum_coeff]
  simp only [coeff_X_pow_mul']
  change (∑ i ∈ a, if i ≤ k then (poly b).coeff (k-i) else 0) = _
  simp only [poly_coeff,← ite_and]
  simp

/-- One integer multiplication gives the number of representations of every
possible raw numerator as a sum of two allowed scaled numerators. -/
theorem packed_sumset {B : ℕ} (a b : Finset ℕ) (base : a.card < B) (k : ℕ) :
    ((∑ i ∈ a, B^i) * (∑ j ∈ b, B^j) / B^k) % B =
    (a.filter fun i => i ≤ k ∧ k-i ∈ b).card := by
  have h := digit (Nat.zero_lt_of_lt base) k (poly a * poly b)
    (fun j => (product_coeff a b j) ▸ (lt_of_le_of_lt (Finset.card_filter_le _ _) base))
  rw [product_coeff] at h
  simpa [poly,eval_finsetSum] using h
end Reachable.Convolution
#print axioms Reachable.Convolution.packed_sumset
