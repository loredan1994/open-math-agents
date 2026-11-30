import Normalize

/-! Every enumerated normalized shape is a radius-two connected lattice animal. -/
namespace HardinLattice
open Finset
inductive Connected : Animal → Prop
  | one (p : P) : Connected {p}
  | more {s : Animal} {q : P} (h : Connected s) (fresh : q ∉ s)
      (hit : ∃ p ∈ s, q-p ∈ jumps) : Connected (insert q s)

theorem connected_shift {s} (h : Connected s) (d : P) : Connected (shift d s) := by
  induction h with
  | one p =>
    have eq : shift d {p} = {p+d} := Finset.image_singleton _ _
    rw [eq]
    exact .one _
  | @more s q con fresh hit ih =>
    rw [shift_insert]
    apply Connected.more ih
    · rintro hm
      obtain ⟨u,hu,eq⟩ := mem_image.mp hm
      exact fresh (add_right_cancel eq ▸ hu)
    · obtain ⟨p,hp,h⟩ := hit
      exact ⟨p+d,mem_image_of_mem _ hp,by simpa only [add_sub_add_right_eq_sub] using h⟩

theorem sound {s k} (h : s ∈ shapes k) : Connected s ∧ s.card=k+1 := by
  induction k generalizing s with
  | zero =>
    have eq : s = {0} := mem_singleton.mp h
    subst s
    exact ⟨.one _,card_singleton _⟩
  | succ k ih =>
    obtain ⟨u,hu,hh⟩ := mem_biUnion.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
    obtain ⟨z,hz,hit⟩ := mem_biUnion.mp (mem_sdiff.mp hq).1
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hit
    have fresh : z+d ∉ u := (mem_sdiff.mp hq).2
    obtain ⟨con,card⟩ := ih hu
    have diff : (z+d)-z=d := by abel
    have adj : (z+d)-z∈jumps := diff.symm ▸ hd
    have grow : Connected (insert (z+d) u) := Connected.more con fresh ⟨z,hz,adj⟩
    refine ⟨connected_shift grow _,?_⟩
    unfold normalize shift
    rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h),card_insert_of_notMem fresh,card]
end HardinLattice
#print axioms HardinLattice.sound
