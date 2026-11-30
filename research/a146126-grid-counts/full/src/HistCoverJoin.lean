import HistOccurs
import HistForward
namespace HardinShapeCert
open HardinLattice Finset

theorem successor {k : ℕ} (src dst : Tree) (flag : Bool)
    (old : ∀ s, accepted k s → s∈src.items) (step : ∀ s∈src.items,goodNext dst flag s)
    {s : Animal} (h : accepted (k+1) s) (paired : flag=true → HardinLattice.paired s) :
    s∈dst.items := by
  unfold accepted at h old
  exact @coverNext src dst flag (shapes k) old step s h paired

theorem raw0 {s : Animal} (h : accepted 0 s) : s∈tree0.items := by
  unfold accepted at h
  have e : s={0} := mem_singleton.mp h
  subst s
  decide +kernel

theorem raw1 {s : Animal} (h : accepted 1 s) : s∈tree1.items :=
  @successor 0 tree0 tree1 false (fun _ => raw0) next0 s h (by simp)
theorem raw2 {s : Animal} (h : accepted 2 s) : s∈tree2.items :=
  @successor 1 tree1 tree2 false (fun _ => raw1) next1 s h (by simp)
theorem raw3 {s : Animal} (h : accepted 3 s) : s∈tree3.items :=
  @successor 2 tree2 tree3 false (fun _ => raw2) next2 s h (by simp)

theorem stage_of_template {s : Animal} (h : s∈templates) :
    ∃ k < 4, accepted (k+1) s ∧ paired s := by
  unfold templates at h
  rw [mem_biUnion] at h
  obtain ⟨k,hk,h⟩ := h
  unfold accepted
  exact ⟨k,mem_range.mp hk,mem_filter.mp h⟩

theorem covers_all {s : Animal} (h : s∈templates) : s∈tree4.items := by
  obtain ⟨k,top,h,hp⟩ := stage_of_template h
  interval_cases k
  · exact Tree.sound (pass1 s (raw1 h) hp)
  · exact Tree.sound (pass2 s (raw2 h) hp)
  · exact Tree.sound (pass3 s (raw3 h) hp)
  · exact @successor 3 tree3 tree4 true (fun _ => raw3) next3 s h (fun _ => hp)

theorem tree_eq : tree4.items.toFinset=templates := by
  ext s
  rw [List.mem_toFinset]
  exact ⟨listed_templates _,covers_all⟩

end HardinShapeCert
#print axioms HardinShapeCert.tree_eq
