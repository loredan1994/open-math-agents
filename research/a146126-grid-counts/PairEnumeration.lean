import PairPartition

namespace HardinPairMargin
open Finset HardinLattice HardinSingle HardinPairCodes HardinGrow GridBoardCoefficient
open scoped Classical
set_option maxRecDepth 4000

theorem partner_filter {n} {z : Code n} (hz : z ∈ smallCodes n) :
    partnerCodes z = (smallCodes n).filter fun v =>
      conflict (draw z) (draw v) ∧ z.1.card + v.1.card ≤ 5 := by
  rw [smallCodes_eq] at hz ⊢
  have zc := (mem_filter.mp hz).1
  ext v
  rw [mem_partnerCodes zc]
  simp only [mem_filter]
  constructor
  · rintro ⟨vc,vs,cf,h⟩
    exact ⟨⟨vc,vs⟩,cf,by rwa [draw_card zc,draw_card vc] at h⟩
  · rintro ⟨⟨vc,vs⟩,cf,h⟩
    exact ⟨vc,vs,cf,by rwa [draw_card zc,draw_card vc]⟩

def fixed (n : ℕ) (s t : Animal) (f : ℕ → ℤ) : ℤ :=
  ∑ d ∈ offsets s t, ∑ z ∈ boardPairs n d,
    pairValue f (relEntry n s z.1) (relEntry n t z.2)

theorem fixed_cells (n : ℕ) (s t : Animal) (f : ℕ → ℤ) :
    fixed n s t f = ∑ p : Cell n, ∑ q : Cell n,
    if (place s p).card=s.card ∧ zerosOK (place s p) ∧
       (place t q).card=t.card ∧ zerosOK (place t q) ∧ conflict (place s p) (place t q)
    then f (key (place s p)+key (place t q)) else 0 := by
  unfold fixed
  rw [←split_offsets n s t (fun p q => pairValue f (relEntry n s p) (relEntry n t q))]
  unfold board
  rw [sum_image (fun _ _ _ _ e => pos_injective n e)]
  apply sum_congr rfl
  intro p _
  rw [sum_image (fun _ _ _ _ e => pos_injective n e)]
  apply sum_congr rfl
  intro q _
  exact conflict_value s t p q f

theorem enumerate (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℤ) :
    (∑ a ∈ allGood n, ∑ b ∈ nearbyPartners a, f (key a+key b)) =
    ∑ s ∈ smallTemplates, ∑ t ∈ smallTemplates,
      if s.card+t.card ≤ 5 then fixed n s t f else 0 := by
  rw [allPairsSum hn (fun a b => f (key a+key b))]
  trans ∑ z ∈ smallCodes n, ∑ v ∈ smallCodes n,
    if conflict (draw z) (draw v) ∧ z.1.card+v.1.card≤5 then f (key (draw z)+key (draw v)) else 0
  · apply sum_congr rfl
    intro z hz
    rw [partner_filter hz,sum_filter]
  simp only [smallCodes,sum_filter,sum_product]
  apply sum_congr rfl
  intro s _
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [fixed_cells]
  simp only [ite_sum_zero]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  simp only [draw]
  split_ifs <;> grind

#print axioms enumerate
end HardinPairMargin
