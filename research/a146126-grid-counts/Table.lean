import Unique
/-! Summation over a fixed dictionary of shapes and bounded translation offsets. -/
open Finset HardinGrow
open private SquareWindows.cutConnected SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1
namespace HardinLattice

theorem sum_templates {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Placement n → A) :
    ∑ t ∈ usable n, f t =
      ∑ s ∈ templates, ∑ a : Cell n,
        if (place s a).card=s.card ∧ zerosOK (place s a) then f (place s a) else 0 := by
  rw [sum_codes,codes,Finset.sum_filter]
  exact Finset.sum_product _ _ _

theorem sum_allowed {A : Type*} [AddCommMonoid A] (n : ℕ) (hn : 2 ≤ n) (f : Placement n → A) :
    let legal := fun s : Placement n => SquareWindows.cutConnected s ∧ s.card ≤ 5 ∧ SquareWindows.goodNeighbours s
    by classical exact (∑ t ∈ (univ.filter legal), f t) =
      ∑ s ∈ templates, ∑ a : Cell n,
        if (place s a).card=s.card ∧ zerosOK (place s a) then f (place s a) else 0 := by
  classical
  change (∑ t ∈ (univ.filter _), f t) = _
  apply Eq.trans _ (sum_templates n f)
  congr 1
  ext s
  rw [mem_filter,mem_usable hn]
  simp only [mem_univ,true_and]

end HardinLattice
#print axioms HardinLattice.sum_allowed
