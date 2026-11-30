import EvalFinal
import Histogram
import BoardBound
import OMAReductions.R_oeis_a146126_R1

namespace HardinSixGrids
open GridCRTData

/-- Six certified histograms suffice for the assigned catalogue theorem,
using only its already-merged problem statement. -/
theorem of_geometry (geometry : ∀ w : Fin 6,
    HardinHistogram.Represents (13+w.val) (scalarHist (scalarClass w))) :
    OMA.R_oeis_a146126_R1.H2 := by
  intro n lo hi
  let w : Fin 6 := ⟨n-13,by omega⟩
  have width : 13+w.val=n := by dsimp [w]; omega
  have H := geometry w
  rw [width] at H
  have target_eq := HardinHistogram.target_value lo
  have nonneg : 0 ≤ HardinHistogram.value n 0x555555555 := by rw [target_eq]; positivity
  have bound : HardinHistogram.value n 0x555555555 ≤ 2^324 := by
    rw [target_eq]; exact_mod_cast GridBoardBound.target_bound lo hi
  have v := certificate w _ (HardinHistogram.satisfies_of_hist lo H) nonneg bound
  have values : ∀ j : Fin 6, expected j =
      (([2829619,4281852,6235203,8794216,12073419,16197324] : List ℕ).getD j.val 0 : ℤ) :=
    by decide +kernel
  rw [target_eq,values w] at v
  exact_mod_cast v

#print axioms of_geometry
end HardinSixGrids
