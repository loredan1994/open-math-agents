import OMAReductions.R_oeis_a357992_R1
import Surj

namespace Lag357992
open OMA.S_oeis_a357992

/-- The permutation assertion in Sycamore's first conjecture. Survexman
proved in upstream PR 154717 that recurrent loss of each prime implies
surjectivity. The recurrence theorem discharges that hypothesis. -/
theorem permutation {a : ℕ → ℕ} (h : IsSeq a) :
    Function.Injective a ∧ ∀ m, (∃ i, a i = m) ↔ 0 < m := by
  refine ⟨seq_injective h,fun m => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact pos_term h i
  · apply OMA.R_oeis_a357992_R1.surj _ a h m
    exact fun _ ha _ hp N => recurrent ha hp N
end Lag357992
#print axioms Lag357992.permutation
