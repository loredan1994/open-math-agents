import OMAReductions.R_oeis_a146126_R1
import Mathlib

/-! Enumerating all bounded radius-two components for Mapika's Hardin board reduction. -/
open private SquareWindows.linked SquareWindows.Connected SquareWindows.cutConnected
  SquareWindows.goodNeighbours SquareWindows.connected_nonempty
  SquareWindows.Connected.one SquareWindows.Connected.add from OMAReductions.R_oeis_a146126_R1

open OMA.S_oeis_a146126 Finset
namespace HardinGrow
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Placement (n : ℕ) := Finset (Cell n)

def axis {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  (if h : 0 < i.val then {⟨i.val-1,by omega⟩} else ∅) ∪
  (if h : i.val+1 < n then {⟨i.val+1,h⟩} else ∅)

theorem mem_axis {n : ℕ} (i j : Fin n) :
    j ∈ axis i ↔ j.val+1=i.val ∨ i.val+1=j.val := by
  by_cases h : 0 < i.val <;> by_cases h' : i.val+1 < n <;>
    simp [axis,h,h',Fin.ext_iff] <;> omega

def neighbours {n} (p : Cell n) : Placement n :=
  ((axis p.1).image fun i => (i,p.2)) ∪ ((axis p.2).image fun j => (p.1,j))

theorem mem_neighbours {n} (p q : Cell n) : q ∈ neighbours p ↔ Adj p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨i,j⟩
  simp [neighbours,mem_axis,Adj,Prod.mk.injEq]; tauto

def radiusTwo {n} (p : Cell n) : Placement n :=
  insert p (neighbours p ∪ (neighbours p).biUnion neighbours)

theorem mem_radiusTwo {n} (p q : Cell n) : q ∈ radiusTwo p ↔ SquareWindows.linked p q := by
  simp only [radiusTwo,mem_insert,mem_union,mem_biUnion,mem_neighbours,SquareWindows.linked]
  tauto

def grow {n} (S : Placement n) : Finset (Placement n) :=
  ((S.biUnion radiusTwo) \ S).image fun q => insert q S

theorem mem_grow {n} (S T : Placement n) :
    T ∈ grow S ↔ ∃ q, q ∉ S ∧ (∃ p ∈ S, SquareWindows.linked p q) ∧ insert q S = T := by
  simp only [grow,mem_image,mem_sdiff,mem_biUnion,mem_radiusTwo]
  grind

/-- Stage k contains the connected placements having k+1 cells. -/
def stage (n : ℕ) : ℕ → Finset (Placement n)
  | 0 => (univ : Placement n).image fun p => {p}
  | k+1 => (stage n k).biUnion grow

theorem mem_stage_sound {n k} {S : Placement n} (hs : S ∈ stage n k) :
    SquareWindows.Connected S ∧ S.card=k+1 := by
  induction k generalizing S with
  | zero =>
    obtain ⟨p,-,rfl⟩ := mem_image.mp hs
    exact ⟨SquareWindows.Connected.one p,card_singleton _⟩
  | succ k ih =>
    obtain ⟨T,hT,hg⟩ := mem_biUnion.mp hs
    obtain ⟨q,hq,linked,rfl⟩ := (mem_grow _ _).mp hg
    obtain ⟨ht,card⟩ := ih hT
    exact ⟨SquareWindows.Connected.add ht hq linked,by rw [card_insert_of_notMem hq,card]⟩

theorem mem_stage_complete {n} {S : Placement n} (h : SquareWindows.Connected S) :
    ∀ k, S.card=k+1 → S ∈ stage n k := by
  induction h with
  | one p =>
    intro k hk
    simp only [card_singleton] at hk
    obtain rfl : k=0 := by omega
    exact mem_image.mpr ⟨p,mem_univ _,rfl⟩
  | @add T q ht hq linked ih =>
    intro k hk
    rw [card_insert_of_notMem hq] at hk
    have ne := SquareWindows.connected_nonempty ht
    have pos := Finset.card_pos.mpr ne
    cases k with
    | zero => omega
    | succ k =>
      exact mem_biUnion.mpr ⟨T,ih k (by omega),(mem_grow _ _).mpr ⟨q,hq,linked,rfl⟩⟩

theorem mem_stage {n k} (S : Placement n) :
    S ∈ stage n k ↔ SquareWindows.Connected S ∧ S.card=k+1 :=
  ⟨mem_stage_sound,fun h => mem_stage_complete h.1 k h.2⟩
end HardinGrow
