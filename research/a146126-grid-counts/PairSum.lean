import PairCodes

namespace HardinPairCodes
open Finset HardinGrow HardinLattice GridBoardCoefficient GridPacked
open scoped Classical

set_option maxRecDepth 3000 in
theorem partner_image {n} (hn : 2 ≤ n) {z : Code n} (hz : z ∈ codes n) :
    (partnerCodes z).image draw = nearbyPartners (draw z) := by
  apply Finset.ext
  intro b
  rw [mem_nearby, small_is_image hn, mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hc,ht,conf,sz⟩ := (mem_partnerCodes (z:=z) hz v).mp hv
    exact ⟨mem_image.mpr ⟨v,mem_filter.mpr ⟨hc,ht⟩,rfl⟩,conf,sz⟩
  · rintro ⟨h,conf,sz⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨hc,ht⟩ := mem_filter.mp hv
    exact ⟨v,(mem_partnerCodes (z:=z) hz v).mpr ⟨hc,ht,conf,sz⟩,rfl⟩

set_option maxRecDepth 3000 in
theorem partner_sum {n} (hn : 2 ≤ n) {z : Code n} (hz : z ∈ codes n)
    {A : Type*} [AddCommMonoid A] (f : HardinGrow.Placement n → A) :
    ∑ b ∈ nearbyPartners (draw z), f b = ∑ v ∈ partnerCodes z, f (draw v) := by
  rw [←partner_image hn hz,sum_image]
  exact (draw_injOn n).mono (fun v hv => ((mem_partnerCodes (z:=z) hz v).mp hv).1)

def smallCodes (n : ℕ) : Finset (Code n) :=
  (smallTemplates ×ˢ (univ : HardinGrow.Placement n)).filter fun z =>
    (place z.1 z.2).card = z.1.card ∧ zerosOK (place z.1 z.2)

theorem smallCodes_eq (n : ℕ) :
    smallCodes n = (codes n).filter fun z => z.1 ∈ smallTemplates := by
  ext ⟨s,a⟩
  simp only [smallCodes,mem_filter,mem_product,mem_univ,and_true,mem_codes,template_small_iff]
  tauto

theorem two_of_mem {n} (hn : 2 ≤ n) {b : HardinGrow.Placement n} (hb : b ∈ allGood n) : 2 ≤ b.card := by
  obtain ⟨h,_,g⟩ := (mem_allGood hn _).mp hb
  exact two_le_of_good h.1 ((good_iff hn b).mp g)

theorem allPairsSum {n} (hn : 2 ≤ n) {A : Type*} [AddCommMonoid A]
    (f : HardinGrow.Placement n → HardinGrow.Placement n → A) :
    (∑ a ∈ allGood n, ∑ b ∈ nearbyPartners a, f a b) =
      ∑ z ∈ smallCodes n, ∑ v ∈ partnerCodes z, f (draw z) (draw v) := by
  rw [allGood_usable hn,sum_codes,smallCodes_eq]
  symm
  calc
    _ = ∑ z ∈ (codes n).filter (fun z => z.1 ∈ smallTemplates),
          ∑ b ∈ nearbyPartners (draw z), f (draw z) b := by
      apply sum_congr rfl
      intro z hz
      exact (partner_sum hn (mem_filter.mp hz).1 _).symm
    _ = _ := by
      apply sum_subset (filter_subset ..)
      intro z hz missing
      have hbig : 3 < z.1.card := by
        have templ := ((mem_codes _ _).mp hz).1
        by_contra! small
        exact missing (mem_filter.mpr ⟨hz,(template_small_iff _).mpr ⟨templ,small⟩⟩)
      have empty : nearbyPartners (draw z) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨sm,_,sz⟩ := (mem_nearby _ _).mp hb
        have := two_of_mem hn ((mem_small hn _).mp sm).1
        rw [draw_card hz] at sz
        omega
      simp [empty]
#print axioms allPairsSum
end HardinPairCodes
