import Marking

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]
variable {U : Finset α} {bad : α → α → Prop} {w : α → Exponent ι} {s : Exponent ι}

/-- Every chain of three mutually consecutive conflicting placements exceeds the budget. -/
def NoTriple (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι) (s : Exponent ι) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, bad a b → bad b c → ¬ w a + w b + w c ≤ s

theorem unique_hit (symm : ∀ {x y}, bad x y → bad y x) (ht : NoTriple U bad w s)
    {a : α} (ha : a ∈ U) {F : Finset α} (hF : F ∈ fiber U bad w s (w a)) :
    (F.filter (bad a)).card ≤ 1 := by
  classical
  obtain ⟨sub,_,sum⟩ := mem_fiber.mp hF
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨bF,ab⟩ := mem_filter.mp hb
  obtain ⟨cF,ac⟩ := mem_filter.mp hc
  by_contra ne
  have psub : {b,c} ⊆ F := insert_subset bF (singleton_subset_iff.mpr cF)
  have bound := sum_le_sum_of_subset (f:=w) psub
  rw [sum_pair ne] at bound
  apply ht b (sub bF) a ha c (sub cF) (symm ab) ac
  rw [←sum,add_comm (w b) (w a),add_assoc]
  exact add_le_add_right bound _

theorem residual_fits (ht : NoTriple U bad w s) {a b : α} (ha : a ∈ U) (hb : b ∈ U)
    (ab : bad a b) {F : Finset α} (hF : F ∈ fiber U bad w s (w a+w b)) :
    Fits bad b F := by
  classical
  obtain ⟨sub,_,sum⟩ := mem_fiber.mp hF
  intro c hc bc
  apply ht a ha b hb c (sub hc) ab bc
  rw [←sum]
  exact add_le_add_right (single_le_sum (fun x _ => (show 0 ≤ w x from zero_le)) hc) _

/-- Count residual families that accept the mark, plus those with a unique conflict. -/
theorem marked_balance (symm : ∀ {x y}, bad x y → bad y x) (refl : ∀ x ∈ U, bad x x)
    (ht : NoTriple U bad w s) {a : α} (ha : a ∈ U) :
    ((fiber U bad w s 0).filter fun F => a ∈ F).card +
      (∑ b ∈ U.filter (bad a), (fiber U bad w s (w a+w b)).card) =
        (fiber U bad w s (w a)).card := by
  classical
  let T := fiber U bad w s (w a)
  let B := U.filter (bad a)
  have one (F : Finset α) (hF : F ∈ T) :
      (if Fits bad a F then 1 else 0) + (F.filter (bad a)).card = 1 := by
    have ub := unique_hit symm ht ha hF
    by_cases h : Fits bad a F
    · have z : F.filter (bad a) = ∅ := filter_eq_empty_iff.mpr h
      simp [h,z]
    · have pos : (F.filter (bad a)).Nonempty := by
        by_contra! he
        exact h (filter_eq_empty_iff.mp he)
      simp only [if_neg h,zero_add]
      exact le_antisymm ub (card_pos.mpr pos)
  have hits : ∑ F ∈ T, (F.filter (bad a)).card =
      ∑ b ∈ B, (T.filter fun F => b ∈ F).card := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (F : Finset α) (b : α) => b ∈ F) (s:=T) (t:=B))
    apply sum_congr rfl
    intro F hF
    congr 1
    ext b
    have sub := (mem_fiber.mp hF).1
    simp [B,Finset.bipartiteAbove]
    grind
  have point (b : α) (hb : b ∈ B) :
      (T.filter fun F => b ∈ F).card = (fiber U bad w s (w a+w b)).card := by
    obtain ⟨hbU,ab⟩ := mem_filter.mp hb
    rw [show (T.filter fun F => b ∈ F).card = _ from marked_card U bad symm refl w s (w a) hbU]
    exact congrArg card (filter_eq_self.mpr (fun F hF => residual_fits ht ha hbU ab hF))
  have mark := marked_card U bad symm refl w s 0 ha
  rw [zero_add] at mark
  rw [mark]
  change (T.filter (Fits bad a)).card + (∑ b ∈ B, _) = T.card
  rw [←sum_congr rfl point,←hits,card_filter,←sum_add_distrib]
  simpa using sum_congr rfl one

end GridMarking
