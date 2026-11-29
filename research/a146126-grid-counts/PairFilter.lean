import GridRecurrence
import TwiceLog

open private SquareWindows.Connected SquareWindows.window SquareWindows.linked from OMAReductions.R_oeis_a146126_R1

namespace GridWindowMultiplicity
open Finset

theorem linkedPairTooLarge {n} (hn : 13 ≤ n) {a b : Finset (Cell n)}
    (ha : SquareWindows.Connected a) (hb : SquareWindows.Connected b)
    (hsize : 5 < a.card + b.card)
    (hab : ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q) :
    ∃ r ≤ 2, ∃ t ≤ 2, 5 < (a ∩ SquareWindows.window n r t).card +
      (b ∩ SquareWindows.window n r t).card := by
  classical
  obtain ⟨p,hp,q,hq,pq⟩ := hab
  have hab := growsUnion (labelledGrows 0 ha) (labelledGrows 1 hb)
    (mem_map_of_mem _ hp) (mem_map_of_mem _ hq) (by exact pq)
  have grow : Grows Prod.snd (taggedTriple a b ∅) := by simpa only [taggedTriple,map_empty,union_empty] using hab
  by_contra! cap
  have small := clusterSize hn Prod.snd (taggedTriple a b ∅)
    (fun r hr t ht => by rw [filterTriple,tripleCard]; simpa using cap r hr t ht) grow Subset.rfl
  simp only [tripleCard,card_empty,add_zero] at small
  omega
end GridWindowMultiplicity

namespace GridBoardCoefficient
open Finset
open scoped Classical

/-- A complete local index for the incompatible partners small enough to contribute. -/
def smallPlacements (n : ℕ) := ((HardinGrow.stage n 1) ∪ HardinGrow.stage n 2).filter HardinGrow.goodLocal

def nearbyPartners {n} (a : Placement n) : Finset (Placement n) :=
  ((a.biUnion HardinGrow.radiusTwo).biUnion (fun q =>
    (smallPlacements n).filter (fun b => q ∈ b))).filter (fun b => a.card+b.card ≤ 5)

theorem mem_small {n} (hn : 2 ≤ n) (b : Placement n) :
    b ∈ smallPlacements n ↔ b ∈ HardinGrow.allGood n ∧ b.card ≤ 3 := by
  simp only [smallPlacements,mem_filter,mem_union,HardinGrow.mem_stage,HardinGrow.mem_allGood hn,
    ←SquareWindows.connected_iff_cut,HardinGrow.good_iff hn]
  constructor
  · rintro ⟨⟨h,sz⟩ | ⟨h,sz⟩,g⟩ <;> exact ⟨⟨h,by omega,g⟩,by omega⟩
  · rintro ⟨⟨con,sz,g⟩,ub⟩
    have lo := HardinGrow.two_le_of_good (SquareWindows.connected_iff_cut.mp con).1 g
    refine ⟨?_,g⟩
    rcases (show b.card = 2 ∨ b.card = 3 by omega) with h | h
    · exact Or.inl ⟨con,h⟩
    · exact Or.inr ⟨con,h⟩

theorem mem_nearby {n} (a b : Placement n) : b ∈ nearbyPartners a ↔
    b ∈ smallPlacements n ∧ conflict a b ∧ a.card+b.card ≤ 5 := by
  simp only [nearbyPartners, mem_filter, mem_biUnion, HardinGrow.mem_radiusTwo, conflict]
  grind

theorem offset_zero_of_large_pair {n} (hn : 13 ≤ n) {s : Axis →₀ ℕ} (hs : s ≤ target)
    {a b : Placement n} (ha : a ∈ HardinGrow.allGood n) (hb : b ∈ HardinGrow.allGood n)
    (ab : conflict a b) (sz : 5 < a.card+b.card) :
    coefficient n s (weight a+weight b) = 0 := by
  obtain ⟨r,hr,t,ht,hwin⟩ := GridWindowMultiplicity.linkedPairTooLarge hn
    (SquareWindows.connected_iff_cut.mpr ((HardinGrow.mem_allGood (by omega) _).mp ha).1)
    (SquareWindows.connected_iff_cut.mpr ((HardinGrow.mem_allGood (by omega) _).mp hb).1) sz ab
  have bad : ¬ weight a + weight b ≤ s := by
    intro h
    have ht' := (h.trans hs) ((⟨r,by omega⟩,⟨t,by omega⟩) : Axis)
    change (a ∩ SquareWindows.window n r t).card + (b ∩ SquareWindows.window n r t).card ≤ 5 at ht'
    omega
  rw [coefficient,GridMarking.offset_card,if_neg bad]
#print axioms offset_zero_of_large_pair
end GridBoardCoefficient
