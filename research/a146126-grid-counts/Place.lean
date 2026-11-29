import Normalize
import Good

/-! Place canonical shapes in the board, rejecting missing occupied partners before translation. -/
open Finset HardinGrow
open private SquareWindows.cutConnected SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1
namespace HardinLattice

def readCell (n : ℕ) (z : P) : Placement n :=
  if h : 0 ≤ z.1 ∧ z.1 < n ∧ 0 ≤ z.2 ∧ z.2 < n then
    {(⟨z.1.toNat,by omega⟩,⟨z.2.toNat,by omega⟩)}
  else ∅

@[simp] theorem mem_readCell {n} (x : Cell n) (z : P) : x ∈ readCell n z ↔ pos x = z := by
  rcases x with ⟨x,y⟩
  rcases z with ⟨u,v⟩
  unfold readCell
  split <;> simp_all [pos,Prod.mk.injEq,Fin.ext_iff] <;> omega

def place {n} (f : Animal) (a : Cell n) : Placement n :=
  f.biUnion fun z => readCell n (z+pos a)

@[simp] theorem mem_place {n} (f : Animal) (a x : Cell n) :
    x ∈ place f a ↔ pos x-pos a ∈ f := by
  simp only [place,mem_biUnion,mem_readCell]
  constructor
  · rintro ⟨z,hz,e⟩
    simpa [e] using hz
  · intro hz
    exact ⟨_,hz,by abel⟩

theorem place_normalize {n} (S : Placement n) (a : Cell n) (ha : pos a=corner (S.image pos)) :
    place (normalize (S.image pos)) a = S := by
  ext p
  rw [mem_place]
  constructor
  · intro hp
    obtain ⟨v,hv,he⟩ := mem_image.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    change pos q + -corner (S.image pos) = pos p-pos a at he
    rw [← ha] at he
    exact pos_injective n (add_right_cancel he) ▸ hq
  · intro hp
    exact mem_image.mpr ⟨pos p,mem_image_of_mem _ hp,by rw [← ha];rfl⟩

theorem has_anchor {n} {S : Placement n} (ne : S.Nonempty) :
    ∃ a : Cell n, pos a=corner (S.image pos) := by
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := reaches_corner (ne.image pos)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact ⟨(u.1,v.2),Prod.ext ex ey⟩

def paired (f : Animal) : Prop :=
  ∀ p ∈ f, ∃ d ∈ units, p+d ∈ f
instance (f : Animal) : Decidable (paired f) := by unfold paired; infer_instance

theorem paired_of_good {n} (s : Placement n) (hg : goodLocal s) : paired (normalize (s.image pos)) := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨w,hw,hw'⟩ := hg.1 q hq
  refine ⟨pos w-pos q,delta_adj ((mem_neighbours _ _).mp hw),?_⟩
  exact mem_image.mpr ⟨pos w,mem_image_of_mem _ hw',by abel⟩

/-- The cardinality check removes translations that extend beyond the board. -/
def translates (n : ℕ) (s : Animal) : Finset (Placement n) :=
  (univ : Placement n).biUnion fun a =>
    let t := place s a
    if t.card=s.card then {t} else ∅

@[irreducible] def templates : Finset Animal :=
  (range 4).biUnion fun k => (shapes (k+1)).filter paired

@[irreducible] def candidates (n : ℕ) : Finset (Placement n) := templates.biUnion (translates n)

theorem candidate_of_allowed {n} (hn : 2 ≤ n) {s : Placement n}
    (hc : SquareWindows.cutConnected s) (sz : s.card ≤ 5) (hg : SquareWindows.goodNeighbours s) :
    s ∈ candidates n := by
  let t := normalize (s.image pos)
  have two := two_le_of_good hc.1 ((good_iff hn s).mp hg)
  have hs : t ∈ shapes ((s.card-2)+1) := by
    rw [show s.card-2+1=s.card-1 by omega]
    exact covers (SquareWindows.connected_iff_cut.mpr hc)
  have ht : t ∈ templates := by
    unfold templates
    rw [mem_biUnion]
    refine ⟨s.card-2,mem_range.mpr (by omega),?_⟩
    rw [mem_filter]
    exact ⟨hs,paired_of_good s ((good_iff hn s).mp hg)⟩
  unfold candidates
  rw [mem_biUnion]
  refine ⟨t,ht,?_⟩
  obtain ⟨a,ha⟩ := has_anchor hc.1
  unfold translates
  rw [mem_biUnion]
  refine ⟨a,mem_univ _,?_⟩
  have hit : place t a=s := place_normalize _ _ ha
  have c1 : (s.image pos).card=s.card := Finset.card_image_of_injective _ (pos_injective n)
  have sz' : t.card=s.card := by
    unfold t normalize shift
    exact (Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)).trans c1
  simp only [hit,sz',if_true,mem_singleton]

/-- Connectedness can be checked on at most 32 subsets of each candidate. -/
def cutTest {n} (S : Placement n) : Prop :=
  S.Nonempty ∧ ∀ T ∈ S.powerset, T.Nonempty →
    (∀ p ∈ T, ∀ q ∈ S, q ∈ radiusTwo p → q ∈ T) → T=S
instance {n} (S : Placement n) : Decidable (cutTest S) := by unfold cutTest; infer_instance

theorem cutTest_iff {n} (s : Placement n) : cutTest s ↔ SquareWindows.cutConnected s := by
  simp only [cutTest,SquareWindows.cutConnected,mem_powerset,mem_radiusTwo]
  constructor <;> rintro ⟨h,hh⟩ <;> refine ⟨h,?_⟩
  · intro d ne sub closed
    exact hh d sub ne closed
  · intro d sub ne closed
    exact hh d ne sub closed

def allPlacements (n : ℕ) : Finset (Placement n) :=
  (candidates n).filter fun s => cutTest s ∧ s.card ≤ 5 ∧ goodLocal s

theorem mem_allPlacements {n} (hn : 2 ≤ n) (s : Placement n) : s ∈ allPlacements n ↔
    SquareWindows.cutConnected s ∧ s.card ≤ 5 ∧ SquareWindows.goodNeighbours s := by
  simp only [allPlacements,mem_filter,cutTest_iff,← good_iff hn]
  constructor
  · rintro ⟨-,h⟩
    exact h
  · rintro ⟨hc,hsize,hg⟩
    have h : s ∈ candidates n := candidate_of_allowed (s := s) hn hc hsize hg
    exact ⟨h,hc,hsize,hg⟩
end HardinLattice
#print axioms HardinLattice.mem_allPlacements
