import RunsCanonical
import RightData

namespace Vincular.Runs
open OMA.S_mo_290487

theorem succession_iff_index {x : ℕ} {w : Word} :
    succession x w ↔ ∃ j, j+1<w.length ∧ entry w j=x ∧ entry w (j+1)=x+1 := by
  constructor
  · rintro ⟨l,r,rfl⟩
    refine ⟨l.length,by simp,?_,?_⟩ <;> simp [entry]
  · rintro ⟨j,hj,eq,eq'⟩
    have hi : j<w.length := by omega
    rw [get_entry hi] at eq
    rw [get_entry hj] at eq'
    have cut := List.take_append_drop j w
    rw [List.drop_eq_getElem_cons hi,List.drop_eq_getElem_cons hj,eq,eq'] at cut
    exact ⟨w.take j,w.drop (j+2),cut.symm⟩

noncomputable def successEdges (N : ℕ) (w : Word) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun e => succession (e.val+1) w)

theorem mem_successEdges {N : ℕ} {w : Word} {e : Fin N} :
    e∈successEdges N w ↔ succession (e.val+1) w := by classical simp [successEdges]

theorem marks_subset {N : ℕ} {w : Word} {E : Finset (Fin N)} :
    E ⊆ successEdges N w ↔ ∀ x∈edges E, succession x w := by
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := mem_edges.mp hx
    exact mem_successEdges.mp (h hi)
  · intro h i hi
    exact mem_successEdges.mpr (h _ (mem_edges.mpr ⟨i,hi,rfl⟩))

/-- This is the success count in the third coordinate of the public left statistic. -/
theorem successEdges_card {N : ℕ} {w : Word} (hw : StandardWord w) (len : w.length=N+1) :
    (successEdges N w).card = ((positions w).filter fun i => i+1<w.length &&
      entry w (i+1) == entry w i+1).length := by
  classical
  let indices := (positions w).filter fun i => i+1<w.length && entry w (i+1) == entry w i+1
  have hn : indices.Nodup := List.nodup_range.filter _
  change (successEdges N w).card=indices.length
  rw [←List.toFinset_card_of_nodup hn]
  have spec (j : ℕ) : j∈indices.toFinset ↔ j+1<w.length ∧ entry w (j+1)=entry w j+1 := by
    simp [indices,positions]; omega
  apply Finset.card_bij (fun e _ => w.idxOf (e.val+1))
  · intro e he
    obtain ⟨j,hle,eq,eq'⟩ := succession_iff_index.mp (mem_successEdges.mp he)
    have hpos := idx_entry (std_nodup hw) (i:=j) (by omega)
    rw [eq] at hpos
    rw [hpos]; exact (spec j).mpr ⟨hle,by omega⟩
  · intro e he f hf eq
    have a : e.val+1∈w := (std_mem hw _).mpr ⟨by omega,by have := e.isLt; omega⟩
    have b : f.val+1∈w := (std_mem hw _).mpr ⟨by omega,by have := f.isLt; omega⟩
    have h := (entry_idx a).symm.trans ((congrArg (entry w) eq).trans (entry_idx b))
    apply Fin.ext; omega
  · intro j hj
    obtain ⟨hle,eq⟩ := (spec j).mp hj
    have val := (std_mem hw _).mp (get_entry (show j<w.length by omega) ▸ List.getElem_mem (l:=w) (n:=j) (by omega))
    have next := (std_mem hw _).mp (get_entry hle ▸ List.getElem_mem (l:=w) hle)
    let e : Fin N := ⟨entry w j-1,by omega⟩
    have ev : e.val+1=entry w j := by dsimp [e]; omega
    refine ⟨e,mem_successEdges.mpr (succession_iff_index.mpr ⟨j,hle,ev.symm,by omega⟩),?_⟩
    rw [ev,idx_entry (std_nodup hw) (i:=j) (by omega)]

theorem erase_filter_comm (x : ℕ) (p : ℕ→Bool) (w : Word) :
    (eraseNext x w).filter p = eraseNext x (w.filter p) := by
  simp only [eraseNext,List.filter_filter]
  congr 1
  funext; exact Bool.and_comm ..

/-- Contracting deletes exactly those marked targets lying below the threshold. -/
theorem contract_rank {E : List ℕ} {w : Word} (desc : E.Pairwise (·>·)) (hn : w.Nodup)
    (hu : ∀ e∈E, succession e w) (a : ℕ) :
    ((contract E w).filter (· < a)).length =
    (w.filter (· < a)).length - E.countP (fun e => decide (e+1<a)) := by
  induction E generalizing w with
  | nil => simp [contract]
  | cons x es ih =>
    have xm : x+1∈w := by obtain ⟨l,r,rfl⟩ := hu x (by simp); simp
    rw [contract,ih (w:=eraseNext x w) (List.pairwise_cons.mp desc).2 (hn.filter _) (erase_valid desc hu),
      erase_filter_comm,List.countP_cons]
    by_cases h : x+1<a
    · rw [erase_size (hn.filter _) (List.mem_filter.mpr ⟨xm,by simpa using h⟩)]
      simp [h]
      omega
    · rw [erase_eq (x:=x) (w:=w.filter (· < a)) (by simp [h])]
      simp [h]

end Vincular.Runs
