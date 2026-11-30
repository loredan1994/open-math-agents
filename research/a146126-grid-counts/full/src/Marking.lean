import Mathlib

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]
abbrev Exponent (ι : Type*) := ι →₀ ℕ

def Independent (bad : α → α → Prop) (F : Finset α) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ bad x y

def Fits (bad : α → α → Prop) (x : α) (F : Finset α) : Prop :=
  ∀ y ∈ F, ¬ bad x y

noncomputable def fiber (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (s d : Exponent ι) : Finset (Finset α) := by
  classical
  exact U.powerset.filter fun F => Independent bad F ∧ d + F.sum w = s

@[simp] theorem mem_fiber {U : Finset α} {bad : α → α → Prop} {w : α → Exponent ι}
    {s d : Exponent ι} {F : Finset α} :
    F ∈ fiber U bad w s d ↔ F ⊆ U ∧ Independent bad F ∧ d + F.sum w = s := by
  classical
  simp [fiber]

theorem marked_card (U : Finset α) (bad : α → α → Prop)
    (symm : ∀ {x y}, bad x y → bad y x) (refl : ∀ x ∈ U, bad x x)
    (w : α → Exponent ι) (s d : Exponent ι) {a : α} (ha : a ∈ U) :
    ((fiber U bad w s d).filter fun F => a ∈ F).card =
    ((fiber U bad w s (d+w a)).filter (fun F => Fits bad a F)).card := by
  classical
  refine card_bij' (fun F _ => F.erase a) (fun F _ => insert a F) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [mem_filter,mem_fiber] at hF ⊢
    obtain ⟨⟨sub,ind,sum⟩,mem⟩ := hF
    refine ⟨⟨(erase_subset ..).trans sub, ?_, ?_⟩, ?_⟩
    · intro x hx y hy ne
      exact ind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) ne
    · rw [add_assoc,add_sum_erase _ _ mem]
      exact sum
    · intro y hy
      exact ind a mem y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
  · intro F hF
    simp only [mem_filter,mem_fiber] at hF ⊢
    obtain ⟨⟨sub,ind,sum⟩,fits⟩ := hF
    have fresh : a ∉ F := fun h => fits a h (refl a ha)
    refine ⟨⟨insert_subset ha sub, ?_, ?_⟩, mem_insert_self ..⟩
    · intro x hx y hy ne
      simp only [mem_insert] at hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact (ne (hx.trans hy.symm)).elim
      · subst x
        exact fits _ hy
      · subst y
        exact fun h => fits _ hx (symm h)
      · exact ind _ hx _ hy ne
    · rw [sum_insert fresh,←add_assoc]
      exact sum
  · intro F hF
    exact insert_erase (mem_filter.mp hF).2
  · intro F hF
    apply erase_insert
    exact fun h => (mem_filter.mp hF).2 a h (refl a ha)

end GridMarking
