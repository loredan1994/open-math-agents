import Place
import Sound
import Jump
/-! Exact enumeration with no post-placement connectivity test. -/
open Finset HardinGrow
open private SquareWindows.linked SquareWindows.Connected SquareWindows.Connected.one SquareWindows.Connected.add
  SquareWindows.cutConnected SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1
namespace HardinLattice

theorem con_of_image {n : ℕ} {t : Animal} (h : Connected t) :
    ∀ b : Placement n, b.image pos=t → SquareWindows.Connected b := by
  induction h with
  | one z =>
    intro b eq
    have mem : z ∈ b.image pos := eq ▸ mem_singleton_self _
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    have same : b={p} := by
      ext q
      rw [mem_singleton]
      constructor
      · intro hq
        apply pos_injective n
        exact mem_singleton.mp (eq ▸ mem_image_of_mem pos hq)
      · rintro rfl
        exact hp
    rw [same]
    exact SquareWindows.Connected.one _
  | @more s z con fresh edge ih =>
    intro b eq
    have mem : z ∈ b.image pos := eq ▸ mem_insert_self ..
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    have old : (b.erase p).image pos=s := by
      rw [Finset.image_erase (pos_injective n),eq,Finset.erase_insert fresh]
    have prev := ih _ old
    have hit : ∃ q ∈ b.erase p, SquareWindows.linked q p := by
      obtain ⟨v,hv,hjump⟩ := edge
      rw [←old] at hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact ⟨q,hq,on_board_link q p hjump⟩
    rw [← Finset.insert_erase hp]
    exact SquareWindows.Connected.add prev (notMem_erase _ _) hit

theorem fits_image {n} (s : Animal) (a : Cell n) (hc : (place s a).card=s.card) :
    (place s a).image pos = shift (pos a) s := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨pos q-pos a,(mem_place _ _ _).mp hq,by abel⟩
  · rw [card_image_of_injective _ (pos_injective n),hc]
    exact Finset.card_image_le

theorem candidate_sound {n} {b : Placement n} (hb : b ∈ candidates n) :
    SquareWindows.cutConnected b ∧ 2 ≤ b.card ∧ b.card ≤ 5 := by
  unfold candidates at hb
  rw [mem_biUnion] at hb
  obtain ⟨s,hs,hit⟩ := hb
  unfold templates at hs
  rw [mem_biUnion] at hs
  obtain ⟨k,hk,hs⟩ := hs
  obtain ⟨con,card⟩ := sound (mem_filter.mp hs).1
  have hk' := mem_range.mp hk
  unfold translates at hit
  rw [mem_biUnion] at hit
  obtain ⟨a,-,hit⟩ := hit
  by_cases hfit : (place s a).card=s.card
  · simp only [hfit,if_true,mem_singleton] at hit
    subst b
    have conv := con_of_image (connected_shift con (pos a)) (place s a) (fits_image s a hfit)
    exact ⟨SquareWindows.connected_iff_cut.mp conv,by omega,by omega⟩
  · simp [hfit] at hit

def placements (n : ℕ) := (candidates n).filter goodLocal

theorem placements_iff {n} (hn : 2 ≤ n) (s : Placement n) : s ∈ placements n ↔
    SquareWindows.cutConnected s ∧ s.card ≤ 5 ∧ SquareWindows.goodNeighbours s := by
  rw [placements,mem_filter,←good_iff hn]
  constructor
  · rintro ⟨h,hg⟩
    obtain ⟨hcon,-,hcard⟩ := candidate_sound h
    exact ⟨hcon,hcard,hg⟩
  · rintro ⟨hcon,hcard,hg⟩
    exact ⟨candidate_of_allowed hn hcon hcard hg,hg⟩

end HardinLattice
#print axioms HardinLattice.placements_iff
