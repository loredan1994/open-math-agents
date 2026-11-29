import Histogram
import Unique

namespace HardinPairCodes
open Finset HardinGrow HardinLattice GridBoardCoefficient GridPacked
open private SquareWindows.linked from OMAReductions.R_oeis_a146126_R1
open scoped Classical

def smallTemplates := (shapes 1 ∪ shapes 2).filter paired

theorem template_small_iff (s : Animal) :
    s ∈ smallTemplates ↔ s ∈ templates ∧ s.card ≤ 3 := by
  unfold smallTemplates templates
  simp only [mem_filter, mem_union, mem_biUnion, mem_range]
  constructor
  · rintro ⟨h1 | h2,hp⟩
    · exact ⟨⟨0,by decide,h1,hp⟩,by have := (sound h1).2; omega⟩
    · exact ⟨⟨1,by decide,h2,hp⟩,by have := (sound h2).2; omega⟩
  · rintro ⟨⟨k,hk,h,hp⟩,sz⟩
    have := (sound h).2
    have low : k = 0 ∨ k = 1 := by omega
    rcases low with rfl | rfl <;> simp_all

theorem draw_card {n} {z : Code n} (h : z ∈ codes n) : (draw z).card = z.1.card :=
  ((mem_codes _ _).mp h).2.1

theorem allGood_usable {n} (hn : 2 ≤ n) : allGood n = usable n := by
  ext s
  rw [mem_allGood hn, mem_usable hn]

theorem small_is_image {n} (hn : 2 ≤ n) :
    smallPlacements n = ((codes n).filter (fun z => z.1 ∈ smallTemplates)).image draw := by
  ext b
  rw [mem_small hn,allGood_usable hn,←image_codes,mem_image]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,sz⟩
    obtain ⟨hs,fit,-⟩ := (mem_codes _ _).mp hz
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,(template_small_iff _).mpr ⟨hs,(draw_card hz) ▸ sz⟩⟩,rfl⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hc,sm⟩ := mem_filter.mp hz
    exact ⟨⟨z,hc,rfl⟩,(draw_card hc).symm ▸ ((template_small_iff _).mp sm).2⟩

/-- Possible relative positions of the second translation. -/
def offsets (s t : Animal) : Animal :=
  (touching s).biUnion (fun x => t.image fun y => x-y)

theorem offset_of_conflict {n} {s t : Animal} {a b : Cell n}
    (h : conflict (place s a) (place t b)) : pos b-pos a ∈ offsets s t := by
  obtain ⟨p,hp,q,hq,pq⟩ := h
  have hs := (mem_place _ _ _).mp hp
  have ht := (mem_place _ _ _).mp hq
  have jump := delta_linked pq
  have touch : pos q-pos a ∈ touching s := by
    exact mem_biUnion.mpr ⟨_,hs,mem_image.mpr ⟨_,jump,by abel⟩⟩
  exact mem_biUnion.mpr ⟨_,touch,mem_image.mpr ⟨_,ht,by abel⟩⟩

def anchors {n} (s t : Animal) (a : Cell n) : Finset (Cell n) :=
  (offsets s t).biUnion (fun d => readCell n (d+pos a))

theorem mem_anchors {n} (s t : Animal) (a b : Cell n) :
    b ∈ anchors s t a ↔ pos b-pos a ∈ offsets s t := by
  simp only [anchors,mem_biUnion,mem_readCell]
  constructor
  · rintro ⟨d,hd,e⟩
    simpa [e] using hd
  · intro h
    exact ⟨_,h,by abel⟩

/-- Fast conflict test: both sets contain at most three cells, so check only their local neighborhoods. -/
def meet {n} (a b : HardinGrow.Placement n) : Prop := ∃ p ∈ a, ∃ q ∈ b, q ∈ radiusTwo p
instance {n} (a b : HardinGrow.Placement n) : Decidable (meet a b) := by unfold meet; infer_instance

theorem meet_iff {n} (a b : HardinGrow.Placement n) : meet a b ↔ conflict a b := by
  simp only [meet,conflict,mem_radiusTwo]

def partnerCodes {n} (z : Code n) : Finset (Code n) :=
  smallTemplates.biUnion fun t => ((anchors z.1 t z.2).image (fun b => (t,b))).filter
    fun p => let b := place p.1 p.2
             b.card = p.1.card ∧ zerosOK b ∧ meet (draw z) b ∧ z.1.card+p.1.card ≤ 5

theorem mem_partnerCodes {n} {z : Code n} (hz : z ∈ codes n) (v : Code n) :
    v ∈ partnerCodes z ↔ v ∈ codes n ∧ v.1 ∈ smallTemplates ∧
      conflict (draw z) (draw v) ∧ (draw z).card + (draw v).card ≤ 5 := by
  rcases z with ⟨s,a⟩
  rcases v with ⟨t,b⟩
  simp only [partnerCodes,mem_biUnion,mem_filter,mem_image,Prod.mk.injEq,mem_codes,meet_iff,draw]
  have fs := ((mem_codes _ _).mp hz).2.1
  constructor
  · rintro ⟨u,hu,⟨v,hv,rfl,rfl⟩,fit,ok,ab,sz⟩
    exact ⟨⟨((template_small_iff _).mp hu).1,fit,ok⟩,hu,ab,by omega⟩
  · rintro ⟨⟨ht,fit,ok⟩,hu,ab,sz⟩
    exact ⟨t,hu,⟨b,(mem_anchors _ _ _ _).mpr (offset_of_conflict ab),rfl,rfl⟩,fit,ok,ab,by omega⟩

#print axioms mem_partnerCodes
end HardinPairCodes
