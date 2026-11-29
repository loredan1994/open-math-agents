import OMAReductions.R_oeis_a146126_R1

/- Coefficient form of @Mapika's placement-family bijection. The nine coordinates
are the nine admissible translates of the window. -/
open private SquareWindows.Point SquareWindows.window SquareWindows.cutConnected
  SquareWindows.goodNeighbours SquareWindows.separated SquareWindows.admissible
  from OMAReductions.R_oeis_a146126_R1
namespace GridBoardCoefficient
open Finset MvPolynomial
abbrev Axis := Fin 3 × Fin 3
abbrev Placement (n : ℕ) := Finset (Fin n × Fin n)
abbrev Family (n : ℕ) := Finset (Placement n)

noncomputable def weight {n : ℕ} (c : Placement n) : Axis →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (c ∩ SquareWindows.window n i.1 i.2).card

noncomputable def target : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 5

def allowed {n : ℕ} (c : Placement n) : Prop :=
  SquareWindows.cutConnected c ∧ c.card ≤ 5 ∧ SquareWindows.goodNeighbours c

noncomputable def families (n : ℕ) : Finset (Family n) := by
  classical
  exact univ.filter fun F => (∀ c ∈ F, allowed c) ∧ SquareWindows.separated F

noncomputable def polynomial (n : ℕ) : MvPolynomial Axis ℕ :=
  ∑ F ∈ families n, monomial (∑ c ∈ F, weight c) 1

theorem exactWeight {n : ℕ} (F : Family n) :
    (∑ c ∈ F, weight c) = target ↔
      ∀ r ≤ 2, ∀ t ≤ 2, (∑ c ∈ F, (c ∩ SquareWindows.window n r t).card) = 5 := by
  constructor
  · intro h r hr t ht
    have e := DFunLike.congr_fun h ((⟨r,by omega⟩,⟨t,by omega⟩) : Axis)
    simpa [weight,target,Finsupp.finsetSum_apply] using e
  · intro h
    ext i
    simpa [weight,target,Finsupp.finsetSum_apply] using h i.1 (by omega) i.2 (by omega)

/-- The desired number of arrays is one coefficient of the independence
polynomial of admissible component placements, weighted by their window counts. -/
theorem count_eq_coeff {n : ℕ} (hn : 13 ≤ n) :
    OMA.S_oeis_a146126.a n = coeff target (polynomial n) := by
  classical
  rw [SquareWindows.source_admissible_count hn, Nat.card_eq_fintype_card, Fintype.card_subtype,
    polynomial, coeff_sum]
  simp only [coeff_monomial, ← card_filter]
  congr 1
  apply Finset.ext
  intro F
  constructor
  · intro hf
    have h := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,h.1,h.2.1⟩,
      (exactWeight F).mpr h.2.2⟩
  · intro hf
    have h := Finset.mem_filter.mp hf
    have h' := Finset.mem_filter.mp h.1
    exact Finset.mem_filter.mpr ⟨mem_univ _,h'.2.1,h'.2.2,(exactWeight F).mp h.2⟩

#print axioms count_eq_coeff
end GridBoardCoefficient
