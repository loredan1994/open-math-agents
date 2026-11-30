import WindowMultiplicity
import BoardCoefficient
import Recurrence
import Good

/- The exact placement family for Hardin's grids satisfies the hypotheses of
the finite coefficient recurrence. The proof counts repetitions in conflicts. -/
open private SquareWindows.linked SquareWindows.linked_sym SquareWindows.separated
  SquareWindows.admissible SquareWindows.cutConnected SquareWindows.window
  from OMAReductions.R_oeis_a146126_R1
namespace GridBoardCoefficient
open Finset
open scoped Classical

def conflict {n} (a b : Placement n) : Prop :=
  ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q

theorem conflictSymm {n} {a b : Placement n} (h : conflict a b) : conflict b a := by
  obtain ⟨p,hp,q,hq,link⟩ := h
  exact ⟨q,hq,p,hp,SquareWindows.linked_sym link⟩

theorem conflictRefl {n} (hn : 2 ≤ n) (a : Placement n) (ha : a ∈ HardinGrow.allGood n) :
    conflict a a := by
  obtain ⟨p,hp⟩ := ((HardinGrow.mem_allGood hn a).mp ha).1.1
  exact ⟨p,hp,p,hp,Or.inl rfl⟩

theorem noTriple {n} (hn : 13 ≤ n) {s : Axis →₀ ℕ} (hs : s ≤ target) :
    GridMarking.NoTriple (HardinGrow.allGood n) conflict weight s := by
  have hn' : 2 ≤ n := by omega
  intro a ha b hb c hc ab bc hle
  have part (x : Placement n) (h : x ∈ HardinGrow.allGood n) :
      SquareWindows.cutConnected x ∧ 2 ≤ x.card := by
    obtain ⟨h1,_,h3⟩ := (HardinGrow.mem_allGood hn' x).mp h
    exact ⟨h1,HardinGrow.two_le_of_good h1.1 ((HardinGrow.good_iff hn' x).mp h3)⟩
  obtain ⟨ca,na⟩ := part a ha
  obtain ⟨cb,nb⟩ := part b hb
  obtain ⟨cc,nc⟩ := part c hc
  obtain ⟨r,hr,t,ht,hex⟩ := GridWindowMultiplicity.linkedTripleTooLarge hn
    (SquareWindows.connected_iff_cut.mpr ca) (SquareWindows.connected_iff_cut.mpr cb)
    (SquareWindows.connected_iff_cut.mpr cc) (by omega) ab bc
  have h := (hle.trans hs) ((⟨r,by omega⟩,⟨t,by omega⟩) : Axis)
  change (a ∩ SquareWindows.window n r t).card + (b ∩ SquareWindows.window n r t).card +
    (c ∩ SquareWindows.window n r t).card ≤ 5 at h
  omega

theorem separated_iff {n} (F : Family n) :
    SquareWindows.separated F ↔ GridMarking.Independent conflict F := by
  constructor
  · intro h x hx y hy ne hxy
    obtain ⟨p,hp,q,hq,pq⟩ := hxy
    exact ne (h x hx y hy p hp q hq pq)
  · intro h x hx y hy p hp q hq link
    by_contra ne
    exact h x hx y hy ne ⟨p,hp,q,hq,link⟩

noncomputable def coefficient (n : ℕ) (s d : Axis →₀ ℕ) : ℕ :=
  (GridMarking.fiber (HardinGrow.allGood n) conflict weight s d).card

theorem count_eq_fiber {n} (hn : 13 ≤ n) : OMA.S_oeis_a146126.a n = coefficient n target 0 := by
  classical
  rw [SquareWindows.source_admissible_count hn, Nat.card_eq_fintype_card, Fintype.card_subtype, coefficient]
  congr 1
  apply Finset.ext
  intro F
  rw [GridMarking.mem_fiber, zero_add]
  constructor
  · intro h
    obtain ⟨ok,sep,w⟩ := (Finset.mem_filter.mp h).2
    exact ⟨fun c hc => (HardinGrow.mem_allGood (by omega) c).mpr (ok c hc),
      (separated_iff _).mp sep,(exactWeight F).mpr w⟩
  · rintro ⟨sub,ind,w⟩
    exact Finset.mem_filter.mpr ⟨mem_univ _,fun c hc => (HardinGrow.mem_allGood (by omega) c).mp
      (sub hc),(separated_iff F).mpr ind,(exactWeight F).mp w⟩

theorem gridRecurrence {n} (hn : 13 ≤ n) (s : Axis →₀ ℕ) (hs : s ≤ target) (i : Axis) :
    s i * coefficient n s 0 +
      (∑ a ∈ HardinGrow.allGood n, weight a i *
        ∑ b ∈ (HardinGrow.allGood n).filter (conflict a), coefficient n s (weight a + weight b)) =
    ∑ a ∈ HardinGrow.allGood n, weight a i * coefficient n s (weight a) :=
  GridMarking.coefficient_recurrence (HardinGrow.allGood n) (@conflict n) (@conflictSymm n)
    (conflictRefl (show 2 ≤ n by omega)) (@weight n) s (noTriple hn hs) i

#print axioms count_eq_fiber
#print axioms gridRecurrence
end GridBoardCoefficient
