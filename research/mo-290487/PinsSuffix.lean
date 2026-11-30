import Pins
import Marks

namespace Vincular.Pins
open Finset

/-- The surviving positions after the prescribed location of 1. -/
def after {n : ℕ} (G : Graph (Fin n)) (p : Fin n) : Finset (Fin n) := Ioi p \ slots G

private theorem mark_inter {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    Ioi p ∩ slots (marks J) = (J.filter (fun j => p.val<j.val)).map Fin.castSuccEmb := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_Ioi,slots_marks,Finset.mem_map, mem_filter]
  constructor
  · rintro ⟨lt,j,hj,rfl⟩; exact ⟨j,⟨hj,lt⟩,rfl⟩
  · rintro ⟨j,⟨hj,lt⟩,rfl⟩; exact ⟨lt,j,hj,rfl⟩

theorem after_one {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    (after (onePins J p) p).card = N-p.val-(J.filter (fun j => p.val<j.val)).card := by
  have inter : Ioi p ∩ slots (onePins J p) = Ioi p ∩ slots (marks J) := by
    ext i
    simp only [onePins,slots_insert,mem_inter,mem_Ioi,mem_insert]
    constructor
    · rintro ⟨h,e|m⟩; · subst i;exact False.elim (lt_irrefl _ h)
      · exact ⟨h,m⟩
    · rintro ⟨h,m⟩; exact ⟨h,Or.inr m⟩
  have eq := card_sdiff_add_card_inter (Ioi p) (slots (onePins J p))
  rw [inter,mark_inter,card_map,Fin.card_Ioi] at eq
  unfold after
  omega

theorem after_two {N : ℕ} (J : Finset (Fin (N+1))) {p q : Fin (N+2)} (qp : q<p) :
    after (twoPins J p q) p = after (onePins J p) p := by
  ext i
  simp only [after,twoPins,slots_insert,mem_sdiff,mem_Ioi,mem_insert,not_or]
  constructor
  · rintro ⟨h,ne,m⟩;exact ⟨h,m⟩
  · rintro ⟨h,m⟩;exact ⟨h,(lt_trans qp h).ne',m⟩

/-- Increasing renumbering takes the suffix to the final contiguous `d` slots. -/
theorem after_ranks {n : ℕ} (G : Graph (Fin n)) (p : Fin n) (i : Fin (n-(slots G).card)) :
    p < (slotOrder G i).val ↔ n-(slots G).card-(after G p).card ≤ i.val := by
  let A := (Finset.univ : Finset (Fin (n-(slots G).card))).filter (fun j => p < (slotOrder G j).val)
  have equiv : A.card=(after G p).card := by
    apply Finset.card_bij (fun j _ => (slotOrder G j).val)
    · intro j hj
      exact Finset.mem_sdiff.mpr ⟨mem_Ioi.mpr (mem_filter.mp hj).2, (slotOrder G j).property⟩
    · intro i _ j _ eq
      exact (slotOrder G).injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨gt,free⟩ := Finset.mem_sdiff.mp hj
      let x : OpenSlots G := ⟨j,free⟩
      exact ⟨(slotOrder G).symm x,by simpa [A,x] using mem_Ioi.mp gt,by simp [x]⟩
  have ib := i.isLt
  constructor
  · intro h
    have incl : Finset.Ici i ⊆ A := by
      intro j hj
      have le := (slotOrder G).monotone (mem_Ici.mp hj)
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le h le⟩
    have card := Finset.card_le_card incl
    rw [Fin.card_Ici,equiv] at card
    omega
  · intro h
    by_contra! bad
    have incl : A ⊆ Finset.Ioi i := by
      intro j hj
      have strict : (slotOrder G i).val < (slotOrder G j).val := lt_of_le_of_lt bad (mem_filter.mp hj).2
      exact mem_Ioi.mpr ((slotOrder G).lt_iff_lt.mp strict)
    have card := Finset.card_le_card incl
    rw [Fin.card_Ioi,equiv] at card
    omega

/-- The protected position is absent from the marks, so `marked_prefix`
with a weak cutoff also counts the strict upper suffix used by `rightRecSet`. -/
theorem relabeled_after {N a : ℕ} (ha : a≤N) (E : Finset (Fin N))
    (free : ∀ j ∈ E.map (Vincular.markRelabel N a ha).toEmbedding, j.val≠N-a) :
    N - (N-a) - ((E.map (Vincular.markRelabel N a ha).toEmbedding).filter
      (fun j => N-a<j.val)).card = a - (E.filter (fun i => i.val<a)).card := by
  let J := E.map (Vincular.markRelabel N a ha).toEmbedding
  have eq : J.filter (fun j => N-a<j.val) = J.filter (fun j => N-a≤j.val) := by
    apply Finset.filter_congr
    intro j mem
    have ne := free j mem
    omega
  change N-(N-a)-(J.filter _).card = _
  rw [eq,Vincular.marked_prefix ha E]
  omega

#print axioms after_one
#print axioms after_ranks
end Vincular.Pins
