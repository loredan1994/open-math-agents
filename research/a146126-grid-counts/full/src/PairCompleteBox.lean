import PairRebase

namespace HardinPairMargin
open Finset HardinGrow HardinLattice HardinSingle

theorem offAnchor {n : ℕ} {s : Animal} {a : P} (hlo : 0 ≤ a.1 ∧ 0 ≤ a.2)
    (hs : ∃ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (bad : ¬onBoard n a) : relEntry n s a = (0,0) := by
  obtain ⟨p,hp,hx,hy⟩ := hs
  unfold relEntry
  apply if_neg
  intro h
  have inside := h.1 p hp
  simp only [onBoard,Prod.fst_add,Prod.snd_add] at bad inside
  omega

theorem sum_all_anchors (n : ℕ) (s t : Animal) (d : P) (f : ℕ → ℤ)
    (hs : ∃ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (ht : ∃ p ∈ t, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    (∑ z ∈ boardPairs n d, pairValue f (relEntry n s z.1) (relEntry n t z.2)) =
    ∑ x ∈ board n, pairValue f (relEntry n (shift (-lowCorner d) s) x)
      (relEntry n (shift (d-lowCorner d) t) x) := by
  rw [rebaseSum n d (fun p q => pairValue f (relEntry n s p) (relEntry n t q))]
  have zero (x : P) (hx : x ∈ board n) (bad : x ∉ jointAnchors n d) :
      pairValue f (relEntry n s (x-lowCorner d)) (relEntry n t (x+d-lowCorner d)) = 0 := by
    have ox := (mem_board _).mp hx
    have nonneg : 0 ≤ (x-lowCorner d).1 ∧ 0 ≤ (x-lowCorner d).2 ∧
        0 ≤ (x+d-lowCorner d).1 ∧ 0 ≤ (x+d-lowCorner d).2 := by
      simp only [onBoard] at ox
      simp only [lowCorner,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
      omega
    by_cases a : onBoard n (x-lowCorner d)
    · have b : ¬onBoard n (x+d-lowCorner d) := fun b => bad (mem_filter.mpr ⟨hx,a,b⟩)
      rw [offAnchor nonneg.2.2 ht b]
      simp [pairValue]
    · rw [offAnchor ⟨nonneg.1,nonneg.2.1⟩ hs a]
      simp [pairValue]
  rw [sum_subset (show jointAnchors n d ⊆ board n from filter_subset ..) zero]
  apply sum_congr rfl
  intro x _
  rw [shiftEntry,shiftEntry]
  congr 2 <;> abel

theorem board_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (g : P → M) :
    ∑ x ∈ board n, g x = ∑ x ∈ range n, ∑ y ∈ range n, g (x,y) := by
  rw [board,sum_image (fun _ _ _ _ e => pos_injective n e),Fintype.sum_prod_type]
  simp only [pos]
  rw [←Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range n, g (x,y)) n]
  apply sum_congr rfl
  intro i _
  exact Fin.sum_univ_eq_sum_range (fun y => g (i.val,y)) n

theorem sample_displacement (n r w h : ℕ) (s t : Animal) (d : P) (f : ℕ → ℤ)
    (hs : ∃ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) (ht : ∃ p ∈ t, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (bx : exactBox (shift (-lowCorner d) s ∪ shift (d-lowCorner d) t) w h)
    (nw : w+5 ≤ n) (nh : h+5 ≤ n) (rw' : w+5 ≤ r) (rh : h+5 ≤ r) :
    (∑ z ∈ boardPairs n d, pairValue f (relEntry n s z.1) (relEntry n t z.2)) =
    HistFold.eval f (samplePair n r w h (shift (-lowCorner d) s) (shift (d-lowCorner d) t)) := by
  rw [sum_all_anchors n s t d f hs ht,board_sum,samplePair_eq bx nw nh rw' rh]
  rfl

#print axioms sum_all_anchors
#print axioms sample_displacement
end HardinPairMargin
