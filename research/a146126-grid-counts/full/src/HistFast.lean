import HistRelative

/-! A placement signature can be computed entirely in coordinates relative to its shape. -/
open Finset HardinGrow HardinLattice GridPacked
namespace HardinSingle

def relVisible (n : ℕ) (ij : Axis) (p : P) : Prop :=
  (ij.1.val : ℤ) ≤ p.1 ∧ p.1 < (ij.1.val+(n-2) : ℕ) ∧ (ij.2.val : ℤ) ≤ p.2 ∧ p.2 < (ij.2.val+(n-2) : ℕ)
instance (n : ℕ) (ij : Axis) (p : P) : Decidable (relVisible n ij p) := by unfold relVisible; infer_instance

theorem vis_pos {n} (ij : Axis) (p : Cell n) : relVisible n ij (pos p) ↔ visible ij p := by
  unfold relVisible visible pos
  dsimp
  omega

def relKey (n : ℕ) (s : Animal) (a : P) : ℕ :=
  encode 9 (fun i => (s.filter fun p => relVisible n (coord i) (p+a)).card)

theorem key_place {n} (s : Animal) (a : Cell n) (fit : (place s a).card = s.card) :
    key (place s a) = relKey n s (pos a) := by
  unfold key relKey
  congr 1
  funext i
  let S := (place s a).filter (fun p => visible (coord i) p)
  let T := s.filter (fun p => relVisible n (coord i) (p+pos a))
  change S.card=T.card
  have e : S.image (fun p => pos p-pos a) = T := by
    ext z
    constructor
    · intro m
      obtain ⟨p,hp,rfl⟩ := mem_image.mp m
      obtain ⟨hp',hv⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_place _ _ _).mp hp', by
        rw [sub_add_cancel]
        exact (vis_pos _ _).mpr hv⟩
    · intro m
      obtain ⟨hz,hv⟩ := mem_filter.mp m
      obtain ⟨p,hp⟩ := (onBoard_iff _ _).mp ((fits_iff s a).mp fit _ hz)
      have hm : pos p-pos a=z := by rw [hp,add_sub_cancel_right]
      apply mem_image.mpr
      exact ⟨p,mem_filter.mpr ⟨(mem_place _ _ _).mpr (hm.symm ▸ hz),(vis_pos _ _).mp (hp.symm ▸ hv)⟩,hm⟩
  have inj : Function.Injective (fun p : Cell n => pos p-pos a)  := by
    intro p q h
    exact pos_injective _ (sub_left_inj.mp h)
  exact (card_image_of_injective S inj).symm.trans (congrArg Finset.card e)

def relEntry (n : ℕ) (s : Animal) (a : P) : HistFold.Term :=
  if (∀ p ∈ s, onBoard n (p+a)) ∧ clear n s a then (relKey n s a,1) else (0,0)

theorem relEntry_eq {n} (s : Animal) (a : Cell n) : relEntry n s (pos a) = entry n s a := by
  by_cases h : (place s a).card = s.card
  · simp only [relEntry,entry,←fits_iff, clear_iff s a h,key_place s a h]
  · simp only [relEntry,entry,←fits_iff,h,false_and,if_false]

end HardinSingle
#print axioms HardinSingle.relEntry_eq
