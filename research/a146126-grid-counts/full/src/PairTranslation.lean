import PairMargin
import HistMargin
import Jump

namespace HardinPairMargin
open Finset HardinLattice HardinSingle HardinPairCodes HardinGrow GridBoardCoefficient

theorem conflict_iff_offsets {n} {s t : Animal} {a b : Cell n}
    (ha : (place s a).card=s.card) (hb : (place t b).card=t.card) :
    conflict (place s a) (place t b) ↔ pos b-pos a ∈ offsets s t := by
  refine ⟨offset_of_conflict,?_⟩
  intro h
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp h
  obtain ⟨y,hyt,xy⟩ := mem_image.mp hy
  obtain ⟨z,hzs,hd⟩ := mem_biUnion.mp hx
  obtain ⟨d,hjump,rfl⟩ := mem_image.mp hd
  obtain ⟨p,ep⟩ := (onBoard_iff _ _).mp ((fits_iff s a).mp ha z hzs)
  obtain ⟨q,eq⟩ := (onBoard_iff _ _).mp ((fits_iff t b).mp hb y hyt)
  refine ⟨p,(mem_place _ _ _).mpr (by simpa [ep] using hzs),q,
    (mem_place _ _ _).mpr (by simpa [eq] using hyt),on_board_link p q ?_⟩
  have total : pos q-pos p=d := by rw [ep,eq]; linear_combination -xy
  exact total.symm ▸ hjump

theorem shiftVisible {n} {s : Animal} (v a : P) :
    relKey n (shift v s) a = relKey n s (v+a) := by
  unfold relKey
  congr 1
  funext i
  unfold shift
  rw [filter_image]
  simp only [add_assoc]
  exact card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem shiftClear {n} (s : Animal) (v a : P) :
    clear n (shift v s) a ↔ clear n s (v+a) := by
  have shifted (p : P) : p+v ∈ shift v s ↔ p ∈ s := by
    unfold shift
    simp
  unfold clear
  constructor
  · intro h p hp d hd ho he
    have a1 : p+v+d = (p+d)+v := by abel
    have a2 (e : P) : p+v+d+e = (p+d+e)+v := by abel
    have z := h (p+v) ((shifted p).mpr hp) d hd (by rwa [a1,add_assoc])
      (by rwa [a1,shifted])
    obtain ⟨e,hem,hon,hout⟩ := z
    refine ⟨e,hem,?_,?_⟩
    · rwa [a2,add_assoc] at hon
    · rwa [a2,shifted] at hout
  · intro h p hp d hd ho he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    have a1 : u+v+d = (u+d)+v := by abel
    have a2 (e : P) : u+v+d+e = (u+d+e)+v := by abel
    have z := h u hu d hd (by rwa [a1,add_assoc] at ho) (by rwa [a1,shifted] at he)
    obtain ⟨e,hem,hon,hout⟩ := z
    exact ⟨e,hem,by rwa [a2,add_assoc],by rwa [a2,shifted]⟩

theorem shiftEntry {n} (s : Animal) (v a : P) :
    relEntry n (shift v s) a = relEntry n s (v+a) := by
  have inside : (∀ p ∈ shift v s, onBoard n (p+a)) ↔ ∀ p ∈ s, onBoard n (p+(v+a)) := by
    constructor
    · intro h p hp
      exact (add_assoc p v a) ▸ h (p+v) (mem_image_of_mem _ hp)
    · intro h p hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      rw [add_assoc]
      exact h u hu
  simp only [relEntry,inside,shiftClear,shiftVisible]

#print axioms conflict_iff_offsets
#print axioms shiftEntry
end HardinPairMargin
