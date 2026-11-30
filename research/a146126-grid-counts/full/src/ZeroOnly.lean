import FinalShapes

/-! Once translated, paired templates only need tests on the empty frontier. -/
open Finset HardinGrow OMA.S_oeis_a146126
open private SquareWindows.cutConnected SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1
namespace HardinLattice

theorem on_board_adj {n} (p q : Cell n) (h : pos q-pos p ∈ units) : Adj p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨i,j⟩
  simp only [units,mem_insert,mem_singleton,pos,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at h
  change (a=i ∧ (b.val+1=j.val ∨ j.val+1=b.val)) ∨ (b=j ∧ (a.val+1=i.val ∨ i.val+1=a.val))
  simp only [Fin.ext_iff]
  rcases h with h|h|h|h <;> omega

theorem paired_fits {n} (s : Animal) (a : Cell n) (ok : paired s) (fit : (place s a).card=s.card) :
    ∀ x ∈ place s a, ∃ y ∈ neighbours x, y ∈ place s a := by
  intro x hx
  obtain ⟨d,hd,hz⟩ := ok _ ((mem_place _ _ _).mp hx)
  have havept : (pos x-pos a+d)+pos a ∈ shift (pos a) s := mem_image_of_mem _ hz
  rw [← fits_image s a fit] at havept
  obtain ⟨y,hy,heq⟩ := mem_image.mp havept
  refine ⟨y,(mem_neighbours _ _).mpr (on_board_adj _ _ ?_),hy⟩
  have eq : pos y - pos x = d := by rw [heq]; abel
  exact eq ▸ hd

theorem candidate_paired {n} {b : Placement n} (hb : b ∈ candidates n) :
    ∀ x ∈ b, ∃ y ∈ neighbours x, y ∈ b := by
  unfold candidates at hb
  rw [mem_biUnion] at hb
  obtain ⟨s,hs,hit⟩ := hb
  unfold templates at hs
  rw [mem_biUnion] at hs
  obtain ⟨k,hk,hs⟩ := hs
  have pair := (mem_filter.mp hs).2
  unfold translates at hit
  rw [mem_biUnion] at hit
  obtain ⟨a,-,hit⟩ := hit
  by_cases fit : (place s a).card=s.card
  · simp only [fit,if_true,mem_singleton] at hit
    subst b
    exact paired_fits s a pair fit
  · simp [fit] at hit

def zerosOK {n} (b : Placement n) : Prop :=
  ∀ x ∈ front b, ∃ y ∈ neighbours x, y ∉ b
instance {n} (b : Placement n) : Decidable (zerosOK b) := by unfold zerosOK; infer_instance

def usable (n : ℕ) : Finset (Placement n) := (candidates n).filter zerosOK

theorem mem_usable {n} (hn : 2 ≤ n) (s : Placement n) : s ∈ usable n ↔
    SquareWindows.cutConnected s ∧ s.card ≤ 5 ∧ SquareWindows.goodNeighbours s := by
  apply Iff.trans _ (placements_iff hn s)
  simp only [usable,placements,mem_filter,goodLocal,zerosOK]
  exact ⟨fun h => ⟨h.1,candidate_paired h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

end HardinLattice
#print axioms HardinLattice.mem_usable
