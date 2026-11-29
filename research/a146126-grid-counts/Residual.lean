import Recurrence

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]

theorem offset_card (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (s d : Exponent ι) :
    (fiber U bad w s d).card = if d ≤ s then (fiber U bad w (s-d) 0).card else 0 := by
  classical
  split_ifs with h
  · congr 1
    ext F
    simp only [mem_fiber,zero_add]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · rintro rfl
      simp
    · intro e
      rw [e,add_comm,tsub_add_cancel_of_le h]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    obtain ⟨_,_,eq⟩ := mem_fiber.mp hF
    apply h
    rw [←eq]
    exact le_self_add

/-- The initial value when each allowed placement contributes a nonzero exponent. -/
theorem constant_card (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (pos : ∀ x ∈ U, w x ≠ 0) : (fiber U bad w 0 0).card = 1 := by
  classical
  have eq : fiber U bad w 0 0 = {∅} := by
    ext F
    simp only [mem_fiber,mem_singleton,zero_add]
    constructor
    · rintro ⟨sub,_,s⟩
      exact eq_empty_iff_forall_notMem.mpr fun x hx => pos x (sub hx)
        (le_antisymm (s ▸ single_le_sum (fun y _ => (show 0 ≤ w y from zero_le)) hx) zero_le)
    · rintro rfl
      simp [Independent]
  simp [eq]

#print axioms offset_card
#print axioms constant_card
end GridMarking
