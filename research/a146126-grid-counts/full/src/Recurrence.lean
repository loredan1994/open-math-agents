import Balance

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]

theorem marked_weight (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (s : Exponent ι) (i : ι) :
    (∑ a ∈ U, w a i * ((fiber U bad w s 0).filter fun F => a ∈ F).card) =
      s i * (fiber U bad w s 0).card := by
  classical
  let T := fiber U bad w s 0
  have item (a : α) :
      w a i * (T.filter fun F => a ∈ F).card = ∑ F ∈ T, if a ∈ F then w a i else 0 := by
    rw [card_filter,mul_sum]
    apply sum_congr rfl
    intro F hF
    split <;> simp_all
  have onF (F : Finset α) (hF : F ∈ T) :
      (∑ a ∈ U, if a ∈ F then w a i else 0) = s i := by
    obtain ⟨sub,_,eq⟩ := mem_fiber.mp hF
    have cut : U.filter (fun a => a ∈ F) = F := by ext x; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
    rw [←sum_filter,cut]
    rw [zero_add] at eq
    simpa [Finsupp.finsetSum_apply] using DFunLike.congr_fun eq i
  change (∑ a ∈ U, w a i * (T.filter fun F => a ∈ F).card) = s i * T.card
  simp_rw [item]
  rw [sum_comm,sum_congr rfl onF]
  simp [Nat.mul_comm]

/-- The integer coefficient recurrence, written with natural additions on opposite sides. -/
theorem coefficient_recurrence (U : Finset α) (bad : α → α → Prop)
    (symm : ∀ {x y}, bad x y → bad y x) (refl : ∀ x ∈ U, bad x x)
    (w : α → Exponent ι) (s : Exponent ι) (ht : NoTriple U bad w s) (i : ι) :
    s i * (fiber U bad w s 0).card +
      (∑ a ∈ U, w a i * ∑ b ∈ U.filter (bad a), (fiber U bad w s (w a+w b)).card) =
      ∑ a ∈ U, w a i * (fiber U bad w s (w a)).card := by
  classical
  rw [←marked_weight U bad w s i,←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [←mul_add,marked_balance (bad:=bad) symm refl ht ha]

#print axioms coefficient_recurrence
end GridMarking
