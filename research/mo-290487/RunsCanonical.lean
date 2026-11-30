import Runs
import Records
import Marks

namespace Vincular.Runs
open OMA.S_mo_290487

theorem markedEquiv_apply (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) (w) :
    (markedEquiv E u desc hn hu w).val = contract E w.val := by
  induction E generalizing u with
  | nil => rfl
  | cons x es ih => apply ih

theorem markedEquiv_symm (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) (v) :
    ((markedEquiv E u desc hn hu).symm v).val = expand E v.val := by
  induction E generalizing u with
  | nil => rfl
  | cons x es ih =>
    change insertNext x _ = insertNext x _
    congr 1
    apply ih

theorem contract_mem {E : List ℕ} {w : Word} {a : ℕ} :
    a∈contract E w ↔ a∈w ∧ ∀ e∈E, a≠e+1 := by
  induction E generalizing w with
  | nil => simp [contract]
  | cons e es ih => simp [contract,ih,erase_mem,and_assoc]

theorem erase_size {x : ℕ} {w : Word} (hn : w.Nodup) (hx : x+1∈w) :
    (eraseNext x w).length=w.length-1 := by
  have h : eraseNext x w = w.erase (x+1) := by
    rw [hn.erase_eq_filter]; apply List.filter_congr
    intro y hy; by_cases eq : y=x+1 <;> simp [eq]
  simp [h,hx]

theorem contract_size {E : List ℕ} {w : Word} (desc : E.Pairwise (·>·)) (hn : w.Nodup)
    (hu : ∀ e∈E, succession e w) :
    (contract E w).length=w.length-E.length := by
  induction E generalizing w with
  | nil => simp [contract]
  | cons x es ih =>
    have xm : x+1∈w := by obtain ⟨l,r,rfl⟩ := hu x (by simp); simp
    rw [contract,ih (w:=eraseNext x w) (List.pairwise_cons.mp desc).2 (hn.filter _) (erase_valid desc hu),erase_size hn xm]
    simp; omega

theorem insert_below (x t : ℕ) (w : Word) :
    below t (insertNext x w)=below t w := by
  induction w generalizing t with
  | nil => rfl
  | cons a l ih =>
    change below t (grow x a ++ insertNext x l) = _
    by_cases eq : a=x
    · subst a
      simp [grow,below,ih]
    · simp [grow,eq,below,ih]

theorem expand_below (E : List ℕ) (t : ℕ) (w : Word) : below t (expand E w) = below t w := by
  induction E with
  | nil => rfl
  | cons x es ih => rw [expand,insert_below,ih]

theorem marked_below (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) (w) (t : ℕ) :
    below t (markedEquiv E u desc hn hu w).val = below t w.val := by
  let f := markedEquiv E u desc hn hu
  have inv := markedEquiv_symm E u desc hn hu (f w)
  change (f.symm (f w)).val = _ at inv
  rw [f.symm_apply_apply] at inv
  exact (expand_below E t _).symm.trans (congrArg (below t) inv.symm)

def edgeVal (N : ℕ) : Fin N ↪ ℕ := ⟨fun i => i.val+1,by intro i j hij; apply Fin.ext; simpa using hij⟩
def edges {N : ℕ} (E : Finset (Fin N)) := (E.map (edgeVal N)).sort (·≥·)
def alphabet (N : ℕ) := List.range' 1 (N+1)
theorem edges_desc {N : ℕ} (E : Finset (Fin N)) : (edges E).Pairwise (·>·) :=
  (E.map (edgeVal N)).sortedGT_sort.pairwise
theorem edges_size {N : ℕ} (E : Finset (Fin N)) : (edges E).length=E.card := by simp [edges]
theorem mem_edges {N : ℕ} {E : Finset (Fin N)} {x : ℕ} : x∈edges E ↔ ∃ i∈E, x=i.val+1 := by
  simp [edges,edgeVal,eq_comm]; rfl

theorem alphabet_marks {N : ℕ} (E : Finset (Fin N)) : ∀ x∈edges E, succession x (alphabet N) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_edges.mp hx
  refine ⟨List.range' 1 i.val,List.range' (i.val+3) (N-1-i.val),?_⟩
  have split := List.range'_append (s:=1) (step:=1) (m:=i.val) (n:=N+1-i.val)
  have h : N+1-i.val=(N-1-i.val)+1+1 := by have := i.isLt; omega
  rw [h,List.range'_succ,List.range'_succ] at split
  simpa [alphabet,show i.val+(N-1-i.val+1+1)=N+1 by have := i.isLt; omega,Nat.add_comm 1 i.val] using split.symm

/-- Contract any choice of marked edges in the catalogue's alphabet 1,...,N+1. -/
def canonicalEquiv {N : ℕ} (E : Finset (Fin N)) :=
  markedEquiv (edges E) (alphabet N) (edges_desc E) (List.nodup_range' 1) (alphabet_marks E)

theorem canonical_size {N : ℕ} (E : Finset (Fin N)) :
    (contract (edges E) (alphabet N)).length=N+1-E.card := by
  rw [contract_size (w:=alphabet N) (edges_desc E) (List.nodup_range' 1) (alphabet_marks E),edges_size]
  simp [alphabet]

end Vincular.Runs
