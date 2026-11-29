import Grow

/-! Restrict the empty-cell neighbour test to the boundary of a placement. -/
open private SquareWindows.cutConnected SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1
open OMA.S_oeis_a146126 Finset
namespace HardinGrow
def front {n} (S : Placement n) : Placement n := (S.biUnion neighbours) \ S

def goodLocal {n} (S : Placement n) : Prop :=
  (∀ p ∈ S, ∃ q ∈ neighbours p, q ∈ S) ∧
  (∀ p ∈ front S, ∃ q ∈ neighbours p, q ∉ S)

instance {n} (S : Placement n) : Decidable (goodLocal S) := by
  unfold goodLocal
  infer_instance

theorem adj_comm {n} (p q : Cell n) : Adj p q ↔ Adj q p := by
  simp only [Adj]
  grind

theorem has_neighbour {n} (hn : 2 ≤ n) (p : Cell n) : (neighbours p).Nonempty := by
  by_cases hi : p.1.val+1<n
  · refine ⟨(⟨p.1.val+1,hi⟩,p.2),(mem_neighbours _ _).mpr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
  · have hp := p.1.isLt
    exact ⟨(⟨p.1.val-1,by omega⟩,p.2),(mem_neighbours _ _).mpr (Or.inr ⟨rfl,Or.inr (by change p.1.val-1+1=p.1.val; omega)⟩)⟩

theorem good_iff {n} (hn : 2 ≤ n) (S : Placement n) : SquareWindows.goodNeighbours S ↔ goodLocal S := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨q,ha,hq⟩ := h p
      exact ⟨q,(mem_neighbours _ _).mpr ha,hq.mpr hp⟩
    · intro p hp
      obtain ⟨q,ha,hq⟩ := h p
      exact ⟨q,(mem_neighbours _ _).mpr ha,fun h => (mem_sdiff.mp hp).2 (hq.mp h)⟩
  · rintro ⟨hd,hl⟩ p
    by_cases hp : p ∈ S
    · obtain ⟨q,hq,hS⟩ := hd p hp
      exact ⟨q,(mem_neighbours _ _).mp hq,iff_of_true hS hp⟩
    · by_cases hb : p ∈ front S
      · obtain ⟨q,hq,hS⟩ := hl p hb
        exact ⟨q,(mem_neighbours _ _).mp hq,iff_of_false hS hp⟩
      · obtain ⟨q,hq⟩ := has_neighbour hn p
        have ha := (mem_neighbours _ _).mp hq
        have hq' : q ∉ S := fun h => hb (mem_sdiff.mpr ⟨mem_biUnion.mpr
          ⟨q,h,(mem_neighbours _ _).mpr ((adj_comm _ _).mp ha)⟩,hp⟩)
        exact ⟨q,ha,iff_of_false hq' hp⟩

theorem two_le_of_good {n} {S : Placement n} (non : S.Nonempty) (h : goodLocal S) : 2 ≤ S.card := by
  obtain ⟨p,hp⟩ := non
  obtain ⟨q,hq,hpq⟩ := h.1 p hp
  have ha := (mem_neighbours _ _).mp hq
  have ne : p ≠ q := by
    rintro rfl
    rcases ha with ⟨-,h|h⟩ | ⟨-,h|h⟩ <;> omega
  have sub : {p,q} ⊆ S := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hpq)
  simpa [ne] using Finset.card_le_card sub

def allGood (n : ℕ) : Finset (Placement n) :=
  ((range 4).biUnion (fun k => stage n (k+1))).filter goodLocal

theorem mem_allGood {n} (hn : 2 ≤ n) (S : Placement n) : S ∈ allGood n ↔
    SquareWindows.cutConnected S ∧ S.card ≤ 5 ∧ SquareWindows.goodNeighbours S := by
  simp only [allGood,mem_filter,mem_biUnion,mem_range,mem_stage,←SquareWindows.connected_iff_cut, good_iff hn]
  constructor
  · rintro ⟨⟨k,hk,con,card⟩,hg⟩
    exact ⟨con,by omega,hg⟩
  · rintro ⟨con,card,hg⟩
    have ne := (SquareWindows.connected_iff_cut.mp con).1
    have two := two_le_of_good ne hg
    exact ⟨⟨S.card-2,by omega,con,by omega⟩,hg⟩
end HardinGrow
#print axioms HardinGrow.mem_allGood
