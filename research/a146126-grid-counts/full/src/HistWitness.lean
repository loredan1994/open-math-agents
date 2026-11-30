import HistTree

namespace HardinShapeCert
open Finset HardinLattice

theorem extend {k : ℕ} {s t : Animal} (source : s∈shapes k) (p q : P)
    (valid : p∈s ∧ q-p∈jumps ∧ q∉s ∧ normalize (insert q s)=t) : t∈shapes (k+1) := by
  obtain ⟨a,b,c,e⟩ := valid
  refine mem_biUnion.mpr ⟨s,source,mem_image.mpr ⟨q,mem_sdiff.mpr ⟨?_,c⟩,e⟩⟩
  exact mem_biUnion.mpr ⟨p,a,mem_image.mpr ⟨q-p,b,by abel⟩⟩

theorem keep {k : ℕ} {s : Animal} (h : s∈shapes (k+1)) (ok : k<4 ∧ paired s) : s∈templates := by
  unfold templates
  rw [mem_biUnion]
  exact ⟨k,mem_range.mpr ok.1,mem_filter.mpr ⟨h,ok.2⟩⟩

@[irreducible] def accepted (k : ℕ) (s : Animal) : Prop := s∈shapes k

theorem seed : accepted 0 {0} := by unfold accepted; decide +kernel

theorem acceptStep {k : ℕ} {s t : Animal} (source : accepted k s) (p q : P)
    (valid : p∈s ∧ q-p∈jumps ∧ q∉s ∧ normalize (insert q s)=t) : accepted (k+1) t := by
  unfold accepted at source ⊢
  exact @extend k s t source p q valid

theorem acceptKeep {k : ℕ} {s : Animal} (h : accepted (k+1) s) (ok : k<4 ∧ paired s) : s∈templates := by
  unfold accepted at h
  exact @keep k s h ok

theorem allNode (P : Animal → Prop) {s : Animal} {k : ℕ} {l r : Tree}
    (hs : P s) (hl : ∀ t∈l.items,P t) (hr : ∀ t∈r.items,P t) :
    ∀ t∈(Tree.node k s l r).items,P t := by
  intro t ht
  have h : t=s ∨ t∈l.items ∨ t∈r.items := by simpa [Tree.items] using ht
  rcases h with rfl|h|h
  · exact hs
  · exact hl _ h
  · exact hr _ h

theorem allEmpty (P : Animal → Prop) : ∀ t∈Tree.empty.items,P t := by simp [Tree.items]

end HardinShapeCert
#print axioms HardinShapeCert.extend
