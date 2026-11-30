import OMAStatements.S_mo_151173

/-! Necessary Abel-mean bounds for David S. Newman’s nine-factor signing problem. Sudharsan Rajendiran registered the original Lean statement. -/

open PowerSeries OMA.S_mo_151173
namespace SignedPartitions

theorem coeff_flat (A : PowerSeries ℤ)
    (h : ∀ n, coeff n (X^9*A) ∈ ({-1,0,1}:Set ℤ)) (n : ℕ) :
    |((coeff n A : ℤ) : ℝ)| ≤ 1 := by
  have hn := h (n+9)
  rw [coeff_X_pow_mul] at hn
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hn
  rcases hn with hh | hh | hh <;> rw [hh] <;> norm_num

theorem row_bound (k : ℕ) (e : ℕ → ℤ) (he : ∀ j, e j=1 ∨ e j = -1) (n : ℕ) :
    |((coeff n (signedFactor k e) : ℤ) : ℝ)| ≤ 1 := by
  simp only [signedFactor,coeff_mk]
  split
  · rcases he (n/k) with hh|hh <;> rw [hh] <;> norm_num
  · norm_num

theorem radius_bound {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (k : ℕ) :
    1-r^k ≤ k*(1-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := pow_le_one₀ hr h1.le (n := k)
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1.le)]

#print axioms coeff_flat
end SignedPartitions


noncomputable section
namespace SignedPartitions

def mass (A : PowerSeries ℤ) (r : ℝ) (n : ℕ) : ℝ :=
  ((PowerSeries.coeff n A : ℤ) : ℝ) * r^n

def eval (A : PowerSeries ℤ) (r : ℝ) : ℝ := ∑' n, mass A r n

theorem mass_mul (A B : PowerSeries ℤ) (r : ℝ) (n : ℕ) :
    mass (A*B) r n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, mass A r p.1 * mass B r p.2 := by
  simp only [mass,PowerSeries.coeff_mul,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←show p.1+p.2=n by simpa using hp,pow_add]
  ring

theorem summable_norm_mass_mul {A B : PowerSeries ℤ} {r : ℝ}
    (hA : Summable (fun n => ‖mass A r n‖)) (hB : Summable (fun n => ‖mass B r n‖)) :
    Summable (fun n => ‖mass (A*B) r n‖) := by
  simpa only [mass_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hA hB

theorem eval_mul {A B : PowerSeries ℤ} {r : ℝ}
    (hA : Summable (fun n => ‖mass A r n‖)) (hB : Summable (fun n => ‖mass B r n‖)) :
    eval (A*B) r = eval A r * eval B r := by
  simpa only [eval,mass_mul] using
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hB).symm

#print axioms eval_mul
#print axioms summable_norm_mass_mul
end SignedPartitions


noncomputable section
open PowerSeries OMA.S_mo_151173 Finset
namespace SignedPartitions

theorem mass_le (A : PowerSeries ℤ) (r : ℝ) (hr : 0 ≤ r)
    (hA : ∀ n, |((coeff n A : ℤ) : ℝ)| ≤ 1) (n : ℕ) : ‖mass A r n‖ ≤ r^n := by
  rw [mass,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr n)]
  simpa using mul_le_mul_of_nonneg_right (hA n) (pow_nonneg hr n)

theorem geom (A : PowerSeries ℤ) (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1)
    (hA : ∀ n, |((coeff n A : ℤ) : ℝ)| ≤ 1) :
    Summable (fun n => ‖mass A r n‖) ∧ |eval A r| ≤ (1-r)⁻¹ := by
  have hs := summable_geometric_of_lt_one hr h1
  have ha := hs.of_nonneg_of_le (fun n => norm_nonneg _) (mass_le A r hr hA)
  refine ⟨ha,?_⟩
  exact (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum (mass_le A r hr hA) hs).trans_eq (tsum_geometric_of_lt_one hr h1))

private theorem eval_prod (f : ℕ → PowerSeries ℤ) (r : ℝ) (U : Finset ℕ)
    (h : ∀ k, Summable (fun n => ‖mass (f k) r n‖)) :
    Summable (fun n => ‖mass (∏ k ∈ U, f k) r n‖) ∧
    eval (∏ k ∈ U, f k) r = ∏ k ∈ U, eval (f k) r := by
  induction U using Finset.induction_on with
  | empty =>
    have unit (n : ℕ) : mass 1 r n = if n=0 then 1 else 0 := by
      rw [mass,coeff_one]; split <;> simp_all
    simp [eval,unit]
    exact summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp_all)
  | @insert k U hk ih =>
    rw [prod_insert hk,prod_insert hk]
    exact ⟨summable_norm_mass_mul (h k) ih.1,(eval_mul (h k) ih.1).trans (by rw [ih.2])⟩

/-- Quantitative simultaneous obstruction for all nine unrestricted sign rows. -/
theorem abel_obstruction (e : ℕ → ℕ → ℤ) (he : ∀ k j, e k j=1 ∨ e k j = -1)
    (flat : ∀ m, coeff m (X^9 * ∏ k ∈ Icc 1 9, signedFactor k (e k)) ∈ ({-1,0,1}:Set ℤ))
    (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) :
    |∏ k ∈ Icc 1 9, ((1-r^k)*eval (signedFactor k (e k)) r)| ≤ 362880*(1-r)^8 := by
  let U := Icc 1 9
  let f := fun k => signedFactor k (e k)
  have rows (k : ℕ) := (geom (f k) r hr h1 (row_bound k _ (he k))).1
  have hp := (eval_prod f r U rows).2
  have hb := (geom (∏ k ∈ U, f k) r hr h1 (coeff_flat _ flat)).2
  have pos (k : ℕ) : 0 ≤ 1-r^k := sub_nonneg.mpr (pow_le_one₀ hr h1.le)
  have scale : (∏ k ∈ U, (1-r^k)) ≤ ∏ k ∈ U, ((k:ℝ)*(1-r)) :=
    prod_le_prod (fun k _ => pos k) (fun k _ => radius_bound hr h1 k)
  have num : (∏ k ∈ U, (k:ℝ)) = 362880 := by
    rw [←Nat.cast_prod]
    exact_mod_cast (show (∏ k ∈ U, k) = (362880:ℕ) by decide)
  have len : U.card=9 := by decide
  change |∏ k ∈ U, ((1-r^k)*eval (f k) r)| ≤ _
  rw [prod_mul_distrib,abs_mul,abs_of_nonneg (prod_nonneg (fun k _ => pos k)),←hp]
  calc
    _ ≤ (∏ k ∈ U, ((k:ℝ)*(1-r)))*(1-r)⁻¹ :=
      mul_le_mul scale hb (abs_nonneg _) (prod_nonneg (by intro k hk; positivity))
    _ = _ := by rw [prod_mul_distrib,num,prod_const,len]; field_simp [ne_of_gt (sub_pos.mpr h1)]

#print axioms abel_obstruction


open Filter Topology

/-- If the nine Abel means converge, at least one row has zero Abel mean. -/
theorem zero_abel_mean (e : ℕ → ℕ → ℤ) (he : ∀ k j, e k j=1 ∨ e k j = -1)
    (flat : ∀ m, coeff m (X^9 * ∏ k ∈ Icc 1 9, signedFactor k (e k)) ∈ ({-1,0,1}:Set ℤ))
    (L : ℕ → ℝ) (limits : ∀ k ∈ Icc 1 9,
      Tendsto (fun r : ℝ => (1-r^k)*eval (signedFactor k (e k)) r) (𝓝[<] 1) (𝓝 (L k))) :
    ∃ k ∈ Icc 1 9, L k=0 := by
  have prodLim := tendsto_finsetProd (Icc 1 9) limits
  have scale : Tendsto (fun r : ℝ => 362880*(1-r)^8) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => 362880*(1-r)^8) (𝓝 1) (𝓝 (362880*(1-1:ℝ)^8)) := (show Continuous (fun r : ℝ => 362880*(1-r)^8) by fun_prop).continuousAt
    simpa using h.mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ r ∧ r < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds (by norm_num : (0:ℝ)<1))).and self_mem_nhdsWithin
  have bound := near.mono (fun r ⟨hr,h1⟩ => abel_obstruction e he flat r hr h1)
  have zero := squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) bound scale
  have eq := tendsto_nhds_unique prodLim.abs zero
  exact Finset.prod_eq_zero_iff.mp (abs_eq_zero.mp eq)

#print axioms zero_abel_mean
end SignedPartitions
