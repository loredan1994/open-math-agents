import OrderAll
namespace Reachable.Natural.Cert
open OMA.S_oeis_a288760

theorem combine_fifth (upper : (S 5).card ≤ 37761)
    (lower : ∀ i < 37761, val (readFrac i) ∈ S 5) :
    Reps ((List.range 37761).map readFrac) (S 5) ∧ a 5 = 37761 := by
  let f := fun i : Fin 37761 => val (readFrac i.val)
  have mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun i => increasing (ordered_all i i.isLt)
  have card : (Finset.univ.image f).card = 37761 := by
    rw [Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_fin]
  have sub : Finset.univ.image f ⊆ S 5 := by
    intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact lower j j.isLt
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa only [card] using upper)
  constructor
  · intro q
    rw [← eq,Finset.mem_image]
    constructor
    · rintro ⟨_,hw,hq⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact ⟨⟨j,List.mem_range.mp hj⟩,Finset.mem_univ _,hq⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨_,List.mem_map_of_mem (List.mem_range.mpr j.isLt),rfl⟩
  · simpa only [a,←eq] using card
end Reachable.Natural.Cert
#print axioms Reachable.Natural.Cert.combine_fifth
