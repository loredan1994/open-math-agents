import Mathlib

namespace ReversalSixes

/-- Each occupied low diagonal contains exactly one pair of block positions. -/
def UniqueBelow (A B : Finset ℕ) (r : ℕ) : Prop :=
  ∀ k < r, ∃! p : ℕ × ℕ, p ∈ A ×ˢ B ∧ p.1+p.2=k

/-- Every pair in the cut belongs to one of the low diagonals. -/
def CompleteCut (A B : Finset ℕ) (r : ℕ) : Prop :=
  ∀ p ∈ A ×ˢ B, p.1+p.2 < r

private theorem sum_low_diagonals (A B : Finset ℕ) (r : ℕ)
    (h : UniqueBelow A B r) (f : ℕ → ℕ) :
    ∑ p ∈ (A ×ˢ B).filter (fun p => p.1+p.2<r), f (p.1+p.2) =
      ∑ k ∈ Finset.range r, f k := by
  apply Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1+p.2)
  · intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  · intro p hp q hq he
    obtain ⟨t,_,ht⟩ := h _ (Finset.mem_filter.mp hp).2
    exact (ht p ⟨(Finset.mem_filter.mp hp).1,rfl⟩).trans
      (ht q ⟨(Finset.mem_filter.mp hq).1,he.symm⟩).symm
  · intro k hk
    obtain ⟨p,⟨hp,he⟩,_⟩ := h k (Finset.mem_range.mp hk)
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,he ▸ Finset.mem_range.mp hk⟩,he⟩
  · intros; rfl

theorem complete_iff_card {A B : Finset ℕ} {r : ℕ} (h : UniqueBelow A B r) :
    CompleteCut A B r ↔ A.card * B.card = r := by
  have count := sum_low_diagonals A B r h (fun _ => 1)
  simp at count
  constructor
  · intro hall
    simpa only [Finset.filter_eq_self.mpr hall, Finset.card_product] using count
  · intro hcard
    have he : (A ×ˢ B).filter (fun p => p.1+p.2<r) = A ×ˢ B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) (by
        rw [Finset.card_product,hcard,count])
    intro p hp
    exact (Finset.mem_filter.mp (show p ∈ (A ×ˢ B).filter (fun p => p.1+p.2<r) by rw [he]; exact hp)).2

theorem complete_iff_max {A B : Finset ℕ} {r : ℕ} (hr : 0 < r)
    (ha : A.Nonempty) (hb : B.Nonempty) (h : UniqueBelow A B r) :
    CompleteCut A B r ↔ A.max' ha + B.max' hb = r-1 := by
  constructor
  · intro hall
    have ub := hall (A.max' ha,B.max' hb) (Finset.mem_product.mpr
      ⟨Finset.max'_mem A ha,Finset.max'_mem B hb⟩)
    obtain ⟨p,⟨hp,hs⟩,_⟩ := h (r-1) (by omega)
    have le := Nat.add_le_add (Finset.le_max' _ _ (Finset.mem_product.mp hp).1)
      (Finset.le_max' _ _ (Finset.mem_product.mp hp).2)
    dsimp only at ub
    omega
  · intro maxeq p hp
    have le := Nat.add_le_add (Finset.le_max' _ _ (Finset.mem_product.mp hp).1)
      (Finset.le_max' _ _ (Finset.mem_product.mp hp).2)
    omega

private theorem expand_product (A B : Finset ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ A, f i)*(∑ j ∈ B, g j) = ∑ p ∈ A ×ˢ B, f p.1*g p.2 := by
  rw [Finset.sum_product' (f:=fun i j => f i*g j),Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem basegeom (r : ℕ) :
    999999*(∑ k ∈ Finset.range r, 1000000^k)+1 = 1000000^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

/-- The cardinality test gives both the low identity and its high reversal
for the decimal blocks 777000 and 858000. -/
theorem exact_block_products {A B : Finset ℕ} {r : ℕ} (hr : 0 < r)
    (h : UniqueBelow A B r) (card : A.card*B.card=r) :
    3*(777*(∑ i ∈ A, 1000000^i))*(858*(∑ j ∈ B, 1000000^j))+2 = 2*1000000^r ∧
    3*(777000*(∑ i ∈ A, 1000000^(r-1-i)))*(858000*(∑ j ∈ B, 1000000^(r-1-j)))+
      2*1000000^r = 2*(1000000^r)^2 := by
  have hall := (complete_iff_card h).2 card
  have sum_rule (f : ℕ → ℕ) : (∑ p ∈ A ×ˢ B, f (p.1+p.2)) = ∑ k ∈ Finset.range r, f k := by
    simpa only [Finset.filter_eq_self.mpr hall] using sum_low_diagonals A B r h f
  let G := ∑ i ∈ Finset.range r, 1000000^i
  have low : (∑ i ∈ A, 1000000^i)*(∑ j ∈ B, 1000000^j) = G := by
    rw [expand_product]
    simpa only [pow_add] using sum_rule (fun k => 1000000^k)
  have high : (∑ i ∈ A, 1000000^(r-1-i))*(∑ j ∈ B, 1000000^(r-1-j)) =
      1000000^(r-1)*G := by
    rw [expand_product]
    calc
      _ = ∑ p ∈ A ×ˢ B, 1000000^(r-1)*1000000^(r-1-(p.1+p.2)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [←pow_add,←pow_add]
        congr 1
        have := hall p hp
        omega
      _ = 1000000^(r-1) * (∑ k ∈ Finset.range r, 1000000^(r-1-k)) := by
        rw [Finset.mul_sum,sum_rule (fun k => 1000000^(r-1)*1000000^(r-1-k))]
      _ = _ := by rw [Finset.sum_range_reflect]
  have geom : 999999*G+1=1000000^r := basegeom r
  have hb : 1000000^(r-1)*1000000=1000000^r :=
    (pow_succ (1000000:ℕ) (r-1)).symm.trans (by rw [Nat.sub_add_cancel hr])
  constructor
  · calc
      _ = 2*(999999*((∑ i ∈ A, 1000000^i)*(∑ j ∈ B, 1000000^j))+1) := by ring
      _ = _ := by rw [low,geom]
  · calc
      _ = 2*(1000000*(999999*((∑ i ∈ A, 1000000^(r-1-i))*(∑ j ∈ B, 1000000^(r-1-j))))+1000000^r) := by ring
      _ = 2*((1000000^(r-1)*1000000)*(999999*G+1)) := by rw [high,←hb]; ring
      _ = _ := by rw [hb,geom]; ring

/-- For an initial segment with only the zeroth flag on one side, every
pair belongs to the low diagonals. -/
theorem singleton_complete {B : Finset ℕ} {r : ℕ} (bound : ∀ j ∈ B, j<r) :
    CompleteCut {0} B r := by
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
  obtain rfl : i=0 := Finset.mem_singleton.mp hi
  simpa using bound j hj

/-- The seed class with only one occupied block in either prefix automatically
satisfies the cardinality test used by `exact_block_products`. -/
theorem singleton_seed_card {A B : Finset ℕ} {r : ℕ} (h : UniqueBelow A B r)
    (boundsA : ∀ i ∈ A, i<r) (boundsB : ∀ j ∈ B, j<r)
    (one : A={0} ∨ B={0}) : A.card*B.card=r := by
  apply (complete_iff_card h).1
  rcases one with rfl | rfl
  · exact singleton_complete boundsB
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    obtain rfl : j=0 := Finset.mem_singleton.mp hj
    simpa using boundsA i hi

end ReversalSixes

#print axioms ReversalSixes.exact_block_products
#print axioms ReversalSixes.singleton_seed_card
