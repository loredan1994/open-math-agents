import Left
namespace Vincular
open OMA.S_mo_290487

theorem anchor_gap {n} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (word π) =
      ((word (anchorEquiv (n+2) π)).idxOf 1) -
      ((word (anchorEquiv (n+2) π)).idxOf 2) - 1 := by
  have hp := idxOf_word (anchorEquiv (n+2) π) (0 : Fin (n+2))
  have hq := idxOf_word (anchorEquiv (n+2) π) (1 : Fin (n+2))
  simp only [Fin.val_zero, Fin.val_one] at hp hq
  rw [anchoredTwo_eval, hp, hq]
  change _ = (letterMap (π 0) (π 0)).val - (letterMap (π 0) (π 1)).val - 1
  have hne : (π 1).val ≠ (π 0).val := by
    intro e
    have e' : (1 : Fin (n+2)) = 0 := π.injective (Fin.ext e)
    simp at e'
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  simp only [letterMap, Equiv.coe_fn_mk, if_pos rfl, if_neg hne]
  split_ifs <;> omega

theorem distribution_congr_equiv {α : Type} (n : ℕ) (f g : Word → α)
    (e : Equiv.Perm (Equiv.Perm (Fin n))) (h : ∀ π, f (word π) = g (word (e π))) :
    distribution n f = distribution n g := by
  let G := fun π : Equiv.Perm (Fin n) => g (word π)
  have he : (fun π : Equiv.Perm (Fin n) => f (word π)) = G ∘ e := funext h
  change Multiset.map _ _ = Multiset.map G _
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem left_gap_distribution (n : ℕ) :
    distribution (n+2) anchoredTwo =
      distribution (n+2) (fun w => w.idxOf 1 - w.idxOf 2 - 1) :=
  distribution_congr_equiv _ _ _ (anchorEquiv _) anchor_gap

#print axioms left_gap_distribution
end Vincular
