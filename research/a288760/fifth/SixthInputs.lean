import CertifiedFifth
import Translate
namespace Reachable.Natural.Small
open OMA.S_oeis_a288760

theorem cover_exact : (cover5.points.map val).toFinset = S 5 := by
  have hnext := reps_next reps4 (by decide +kernel)
  have sub : S 5 ⊆ (cover5.points.map val).toFinset := by
    intro q hq
    obtain ⟨w,hw,eq⟩ := (hnext q).mpr hq
    change w ∈ (rect table4 table4).toList at hw
    obtain ⟨x,hx,y,hy,r,hr,rfl⟩ := (mem_rect _ _ _).mp hw
    have one := List.all_eq_true.mp (every_row x hx) y hy
    have hit := List.all_eq_true.mp one r hr
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,cover5.member valid_cover _ hit,eq⟩)
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le sub
  calc
    _ ≤ _ := List.toFinset_card_le _
    _ = cover5.capacity := by simp [Cover.length_points]
    _ = 37761 := by decide +kernel
    _ = (S 5).card := Cert.fifth.symm

theorem mask_reachable {d i : ℕ} (bit : (cover5.lookup d).testBit i = true) :
    (i : ℚ)/d ∈ S 5 := by
  rw [← cover_exact]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,d),cover5.member valid_cover _ bit,rfl⟩)

theorem translated_reachable {d a k : ℕ} (hd : 0 < d)
    (ha : (cover5.lookup 1).testBit a = true)
    (hk : Reachable.Translation.hit (cover5.lookup d) (a*d) k = true) :
    (k : ℚ)/d ∈ S 6 := by
  apply Reachable.Translation.sixth hd _ (fun i h => mask_reachable h) hk
  simpa using mask_reachable ha
end Reachable.Natural.Small
#print axioms Reachable.Natural.Small.cover_exact
#print axioms Reachable.Natural.Small.translated_reachable
