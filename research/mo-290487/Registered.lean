import RootFibers
import Pins
namespace Vincular
open OMA.S_mo_290487

abbrev PermN (n : ℕ) := Equiv.Perm (Fin (n+2))
abbrev Lstat {n : ℕ} (π : PermN n) := leftStats (word π)
abbrev Rstat {n : ℕ} (π : PermN n) := plainRight (word π)
noncomputable def leftMarks {n : ℕ} (π : PermN n) := Runs.successEdges (n+1) (word π)
def rightMarks {n : ℕ} (π : PermN n) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => entry (word π) i.val = i.val+2

theorem leftMarks_card {n : ℕ} (π : PermN n) : (leftMarks π).card=(Lstat π).2.2.1 :=
  Runs.successEdges_card (by simpa only [StandardWord,word,List.length_ofFn] using word_perm π)
    (by simp only [word,List.length_ofFn])

theorem rightMarks_card {n : ℕ} (π : PermN n) : (rightMarks π).card=(Rstat π).2.2.1 := by
  let w := word π
  let indices := (positions w).filter fun i => entry w i == i+2
  change _ = indices.length
  have hn : indices.Nodup := List.Nodup.filter _ (List.nodup_range)
  rw [← List.toFinset_card_of_nodup hn]
  have hw : StandardWord w := by simpa only [StandardWord,w,word,List.length_ofFn] using word_perm π
  have hlen : w.length = n+2 := List.length_ofFn
  have spec (i : ℕ) : i∈indices.toFinset ↔ i<w.length ∧ entry w i=i+2 := by
    simp [indices,positions,and_comm]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact (spec _).mpr ⟨by have := i.isLt; omega,(Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ hi
    exact Fin.ext hi
  · intro i hi
    obtain ⟨hle,he⟩ := (spec i).mp hi
    have hb := (std_mem hw (entry w i)).mp (by simpa [entry,hle] using (List.getElem_mem (l:=w) (n:=i) hle))
    exact ⟨⟨i,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

/-- The remaining statement only compares finite sets with a prescribed
first value, record count, marks, and optionally a positive anchor count. -/
def markFor (n a : ℕ) : Equiv.Perm (Fin (n+1)) :=
  markRelabel (n+1) (min (a-1) (n+1)) (min_le_right _ _)

theorem root_of_marked_counts
    (h : ∀ (n : ℕ) (k : Option ℕ), k ≠ some 0 → ∀ a r (E : Finset (Fin (n+1))),
      ((slice (@Lstat n) k a r).filter fun π => E ⊆ leftMarks π).card =
      ((slice (@Rstat n) k a r).filter fun σ => E.map (markFor n a).toEmbedding ⊆ rightMarks σ).card) :
    type_of% @OMA.S_mo_290487.main := by
  apply full_of_plain
  intro n
  exact observations_of_slices (@Lstat n) (@Rstat n) leftMarks rightMarks
    leftMarks_card rightMarks_card (markFor n) (h n)
#print axioms root_of_marked_counts
end Vincular
