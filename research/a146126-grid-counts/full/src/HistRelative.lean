import HistShape

/-! Express the boundary test on the unshifted shape using four integer displacements. -/
open Finset HardinGrow HardinLattice
namespace HardinSingle

def onBoard (n : ℕ) (z : P) : Prop := 0 ≤ z.1 ∧ z.1 < n ∧ 0 ≤ z.2 ∧ z.2 < n
instance (n : ℕ) (z : P) : Decidable (onBoard n z) := by unfold onBoard; infer_instance

theorem onBoard_iff (n : ℕ) (z : P) : onBoard n z ↔ ∃ p : Cell n, pos p = z := by
  rcases z with ⟨x,y⟩
  constructor
  · rintro ⟨hx,hx',hy,hy'⟩
    exact ⟨(⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩),by simp [pos]; omega⟩
  · rintro ⟨⟨u,v⟩,h⟩
    have q := u.isLt
    have r := v.isLt
    simp only [pos,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    unfold onBoard
    dsimp
    omega

theorem fits_iff {n} (s : Animal) (a : Cell n) :
    (place s a).card=s.card ↔ ∀ z ∈ s, onBoard n (z+pos a) := by
  constructor
  · intro h z hz
    have m : z+pos a ∈ shift (pos a) s := mem_image_of_mem _ hz
    rw [←fits_image s a h] at m
    obtain ⟨p,-,hp⟩ := mem_image.mp m
    exact (onBoard_iff _ _).mpr ⟨p,hp⟩
  · intro hh
    suffices (place s a).image pos = shift (pos a) s by
      have e := congrArg Finset.card this
      simpa only [shift, Finset.card_image_of_injective _ (pos_injective n),
        Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)] using e
    ext q
    constructor
    · rintro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨pos p-pos a,(mem_place _ _ _).mp hp,sub_add_cancel ..⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨p,hp⟩ := (onBoard_iff _ _).mp (hh z hz)
      exact mem_image.mpr ⟨p,(mem_place _ _ _).mpr (by rwa [hp,add_sub_cancel_right]),hp⟩

/-- Pointwise test on relative integer coordinates, with no finite board allocation. -/
def clear (n : ℕ) (s : Animal) (a : P) : Prop :=
  ∀ z ∈ s, ∀ d ∈ units, onBoard n ((z+d)+a) → z+d ∉ s →
    ∃ e ∈ units, onBoard n ((z+d+e)+a) ∧ z+d+e ∉ s

instance (n : ℕ) (s : Animal) (a : P) : Decidable (clear n s a) := by
  unfold clear
  infer_instance

theorem clear_iff {n} (s : Animal) (a : Cell n) (fit : (place s a).card=s.card) :
    clear n s (pos a) ↔ zerosOK (place s a) := by
  constructor
  · intro h p hp
    obtain ⟨hx,free⟩ := mem_sdiff.mp hp
    obtain ⟨q,hq,adj⟩ := mem_biUnion.mp hx
    have hq' := (mem_place _ _ _).mp hq
    have hd := delta_adj ((mem_neighbours _ _).mp adj)
    have eq : (pos q-pos a)+(pos p-pos q) = pos p-pos a := by abel
    have on := (onBoard_iff _ _).mpr ⟨p,rfl⟩
    have hh := h _ hq' _ hd (by rwa [eq,sub_add_cancel]) (by rwa [eq,←mem_place])
    obtain ⟨e,he,bo,bl⟩ := hh
    obtain ⟨t,ht⟩ := (onBoard_iff _ _).mp bo
    rw [eq] at ht bl
    refine ⟨t,(mem_neighbours _ _).mpr (on_board_adj _ _ ?_),?_⟩
    · convert he using 1
      rw [ht]
      abel
    · rw [mem_place,ht]
      simpa only [add_sub_cancel_right] using bl
  · intro h z hz d hd bo bl
    obtain ⟨q,hq⟩ := (onBoard_iff _ _).mp ((fits_iff s a).mp fit _ hz)
    obtain ⟨p,hp⟩ := (onBoard_iff _ _).mp bo
    have hm : q ∈ place s a := (mem_place _ _ _).mpr (by rwa [hq,add_sub_cancel_right])
    have fr : p ∈ front (place s a) := by
      apply mem_sdiff.mpr
      refine ⟨mem_biUnion.mpr ⟨q,hm,(mem_neighbours _ _).mpr (on_board_adj _ _ ?_)⟩,?_⟩
      · rw [hp,hq]
        convert hd using 1
        abel
      · rwa [mem_place,hp,add_sub_cancel_right]
    obtain ⟨t,ht,ht'⟩ := h p fr
    have he := delta_adj ((mem_neighbours _ _).mp ht)
    refine ⟨pos t-pos p,he,?_,?_⟩
    · refine (onBoard_iff _ _).mpr ⟨t,?_⟩
      rw [hp]
      abel
    · rw [mem_place] at ht'
      convert ht' using 1
      rw [hp]
      abel

end HardinSingle
#print axioms HardinSingle.clear_iff
