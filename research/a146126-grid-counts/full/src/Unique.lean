import ZeroOnly

/-! Injectivity of canonical placement codes and direct sums of placement statistics. -/
open Finset HardinGrow
namespace HardinLattice

theorem corner_normalize {s : Animal} (h : s.Nonempty) : corner (normalize s) = 0 := by
  rw [normalize,corner_shift _ h,add_neg_cancel]

theorem corner_shapes {k} {s : Animal} (h : s ∈ shapes k) : corner s=0 := by
  cases k with
  | zero =>
    have eq : s = {0} := mem_singleton.mp h
    simp [eq,corner]
  | succ k =>
    obtain ⟨t,ht,hit⟩ := mem_biUnion.mp h
    obtain ⟨q,-,rfl⟩ := mem_image.mp hit
    exact corner_normalize (Finset.insert_nonempty _ _)

theorem template_properties {s : Animal} (hs : s ∈ templates) : s.Nonempty ∧ corner s = 0 := by
  unfold templates at hs
  rw [mem_biUnion] at hs
  obtain ⟨k,hk,h⟩ := hs
  have hit := (mem_filter.mp h).1
  have c := (sound hit).2
  exact ⟨Finset.card_pos.mp (by omega),corner_shapes hit⟩

abbrev Code (n : ℕ) := Animal × Cell n

def codes (n : ℕ) : Finset (Code n) :=
  (templates.product univ).filter fun z => (place z.1 z.2).card=z.1.card ∧ zerosOK (place z.1 z.2)

def draw {n} (z : Code n) := place z.1 z.2

theorem mem_codes {n} (s : Animal) (a : Cell n) :
    (s,a) ∈ codes n ↔ s ∈ templates ∧ (place s a).card = s.card ∧ zerosOK (place s a) := by
  have eq : (s,a) ∈ templates.product (univ : Placement n) ↔ s ∈ templates ∧ a ∈ (univ : Placement n) := Finset.mem_product
  unfold codes
  rw [mem_filter,eq]
  simp only [mem_univ,and_true]

theorem decode {n} (s : Animal) (a : Cell n) (hs : s ∈ templates) (fit : (place s a).card=s.card) :
    corner ((place s a).image pos)=pos a ∧ normalize ((place s a).image pos)=s := by
  rw [fits_image s a fit]
  obtain ⟨ne,can⟩ := template_properties hs
  refine ⟨by rw [corner_shift _ ne,can,zero_add],?_⟩
  rw [normalize_shift,normalize,can,neg_zero]
  change (s.image fun p => p+0) = s
  simp only [add_zero,Finset.image_id']

theorem draw_injOn (n : ℕ) : Set.InjOn (@draw n) (codes n : Set (Code n)) := by
  rintro ⟨s,a⟩ h ⟨t,b⟩ h' eq
  obtain ⟨hs,fs,-⟩ := (mem_codes _ _).mp h
  obtain ⟨ht,ft,-⟩ := (mem_codes _ _).mp h'
  change place s a=place t b at eq
  obtain ⟨ca,cs⟩ := decode s a hs fs
  obtain ⟨cb,ct⟩ := decode t b ht ft
  rw [eq] at ca cs
  exact Prod.ext (cs.symm.trans ct) (pos_injective n (ca.symm.trans cb))

theorem image_codes (n : ℕ) : (codes n).image draw = usable n := by
  ext t
  rw [mem_image,usable,mem_filter]
  constructor
  · rintro ⟨⟨s,a⟩,h,rfl⟩
    obtain ⟨hs,fit,zero⟩ := (mem_codes _ _).mp h
    refine ⟨?_,zero⟩
    unfold candidates
    rw [mem_biUnion]
    refine ⟨s,hs,?_⟩
    unfold translates
    rw [mem_biUnion]
    exact ⟨a,mem_univ _,by simp only [fit,if_true,draw,mem_singleton]⟩
  · rintro ⟨h,zero⟩
    unfold candidates at h
    rw [mem_biUnion] at h
    obtain ⟨s,hs,hit⟩ := h
    unfold translates at hit
    rw [mem_biUnion] at hit
    obtain ⟨a,-,hit⟩ := hit
    by_cases fit : (place s a).card=s.card
    · simp only [fit,if_true,mem_singleton] at hit
      subst t
      exact ⟨(s,a),(mem_codes _ _).mpr ⟨hs,fit,zero⟩,rfl⟩
    · simp [fit] at hit

theorem sum_codes {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Placement n → A) :
    ∑ t ∈ usable n, f t = ∑ z ∈ codes n, f (draw z) := by
  rw [←image_codes,Finset.sum_image]
  exact draw_injOn n

end HardinLattice
#print axioms HardinLattice.sum_codes
