import Histogram

namespace GridBoardCoefficient
open Finset
open scoped Classical
abbrev Exp := Axis →₀ ℕ
def rank (s : Exp) := ∑ i : Axis, s i

noncomputable def rest (v : Exp → ℕ) (s d : Exp) := if d ≤ s then v (s-d) else 0

def Normalized (n : ℕ) (v : Exp → ℕ) : Prop :=
  v 0 = 1 ∧ ∀ s ≤ target, ∀ i : Axis,
    s i * v s + (∑ a ∈ HardinGrow.allGood n, weight a i *
      ∑ b ∈ (HardinGrow.allGood n).filter (conflict a), rest v s (weight a+weight b)) =
      ∑ a ∈ HardinGrow.allGood n, weight a i * rest v s (weight a)

theorem rank_pos {d : Exp} (h : d ≠ 0) : 0 < rank d := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! no
    exact h (by ext i; exact no i)
  exact (Nat.pos_of_ne_zero hi).trans_le (single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ i))

theorem rank_drop {s d : Exp} (inc : d ≤ s) (positive : d ≠ 0) : rank (s-d) < rank s := by
  have e : rank (s-d) + rank d = rank s := by
    unfold rank
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (inc i))
  have := rank_pos positive
  omega

theorem recurrenceUnique {n} (hn : 13 ≤ n) {v u : Exp → ℕ}
    (hv : Normalized n v) (hu : Normalized n u) :
    ∀ s ≤ target, v s = u s := by
  intro s
  induction s using (measure rank).wf.induction with
  | h s ih =>
    intro sub
    by_cases empty : s = 0
    · subst s; exact hv.1.trans hu.1.symm
    obtain ⟨i,positive⟩ : ∃ i, 0 < s i := by
      by_contra! no
      exact empty (by ext j; exact Nat.eq_zero_of_le_zero (no j))
    have residual (d : Exp) (hd : d ≠ 0) : rest v s d = rest u s d := by
      unfold rest
      split_ifs with fit
      · exact ih (s-d) (rank_drop fit hd) ((tsub_le_self : s-d ≤ s).trans sub)
      · rfl
    have posA (a : Placement n) (ha : a ∈ HardinGrow.allGood n) := HardinHistogram.weight_nonzero hn a ha
    have singles : (∑ a ∈ HardinGrow.allGood n, weight a i * rest v s (weight a)) =
        ∑ a ∈ HardinGrow.allGood n, weight a i * rest u s (weight a) :=
      sum_congr rfl (fun a ha => by rw [residual _ (posA a ha)])
    have pairs : (∑ a ∈ HardinGrow.allGood n, weight a i *
        ∑ b ∈ (HardinGrow.allGood n).filter (conflict a), rest v s (weight a+weight b)) =
      ∑ a ∈ HardinGrow.allGood n, weight a i *
        ∑ b ∈ (HardinGrow.allGood n).filter (conflict a), rest u s (weight a+weight b) := by
      apply sum_congr rfl; intro a ha
      congr 1
      apply sum_congr rfl; intro b _
      apply residual
      intro zero
      exact posA a ha (add_eq_zero.mp zero).1
    have h := hv.2 s sub i
    rw [pairs,singles,←hu.2 s sub i] at h
    exact Nat.eq_of_mul_eq_mul_left positive (Nat.add_right_cancel h)

theorem normalized_fiber {n} (hn : 13 ≤ n) :
    Normalized n (fun s => coefficient n s 0) := by
  refine ⟨GridMarking.constant_card _ _ _ (HardinHistogram.weight_nonzero hn),?_⟩
  intro s hs i
  have eq (d : Exp) : rest (fun x => coefficient n x 0) s d = coefficient n s d :=
    (GridMarking.offset_card (HardinGrow.allGood n) (@conflict n) (@weight n) s d).symm
  simp only [eq]
  exact gridRecurrence hn s hs i

#print axioms recurrenceUnique
end GridBoardCoefficient
