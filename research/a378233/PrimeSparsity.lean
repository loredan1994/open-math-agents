import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
namespace PrimeGap378233
open Filter Real

/-- Chebyshev's bound makes any fixed multiple of π(n) smaller than n
on the tail, including arbitrary fixed additive overhead. -/
theorem eventually_sparse (C D : ℕ) : ∃ Q : ℕ, ∀ q ≥ Q, C*q.primeCounting+D < q := by
  have approx := (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)).filter_mono
    (show Filter.map (fun n : ℕ => (n : ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  have logs : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have big := logs.eventually (eventually_gt_atTop (2*((C : ℝ)+1)*(Real.log 4+1)))
  change ∀ᶠ n : ℕ in atTop, (Nat.primeCounting ⌊(n:ℝ)⌋₊ : ℝ) ≤ (log 4+1)*n/log n at approx
  simp only [Nat.floor_natCast] at approx
  apply eventually_atTop.mp
  filter_upwards [approx,big,eventually_gt_atTop (2*D+1)] with n h l gt
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hc : 0 ≤ (C : ℝ) := by positivity
  have cpos : 0 < Real.log 4+1 := by positivity
  have pp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have v : (n.primeCounting : ℝ)*Real.log n ≤ (Real.log 4+1)*n := (le_div_iff₀ hlog).mp h
  have dd : 2*(D : ℝ) < n := by exact_mod_cast (show 2*D < n by omega)
  have countbound : (2*(C : ℝ))*(n.primeCounting : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right (a:=Real.log n) _ hlog
    calc
      2*(C : ℝ)*n.primeCounting*Real.log n =
          2*(C : ℝ)*(n.primeCounting*Real.log n) := by ring
      _ ≤ 2*(C : ℝ)*((Real.log 4+1)*n) := by gcongr
      _ ≤ n*Real.log n := by
        have margin : 0 ≤ Real.log n-2*(C : ℝ)*(Real.log 4+1) := by linarith
        nlinarith [mul_nonneg pp.le margin]
  exact_mod_cast (show (C : ℝ)*n.primeCounting+D < n by linarith)

theorem eventually_count_contradiction : ∃ Q : ℕ, ∀ q ≥ Q,
    3^5*(256*q.primeCounting+2) < (q-1)/(256*256) := by
  obtain ⟨Q,h⟩ := eventually_sparse (65536*243*256) (65536*(243*2+1))
  refine ⟨Q,fun q hq => ?_⟩
  have := h q hq
  norm_num at * <;> omega

end PrimeGap378233
#print axioms PrimeGap378233.eventually_count_contradiction
