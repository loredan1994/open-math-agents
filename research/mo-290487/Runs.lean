import Statement

/-! Reversible contraction of marked successions for FindStat's MO 290487.
The public permutation-word statement is due to SantaDemolisher. -/
namespace Vincular.Runs
open OMA.S_mo_290487

/-- The two specified values are consecutive in the word in the indicated order. -/
def succession (x : ℕ) (w : Word) := ∃ l r : Word, w=l++x::(x+1)::r

def eraseNext (x : ℕ) (w : Word) : Word := w.filter (fun y => decide (y≠x+1))
def grow (x y : ℕ) : Word := if y=x then [x,x+1] else [y]
def insertNext (x : ℕ) (w : Word) : Word := w.flatMap (grow x)

/-- Marks are listed from largest to smallest.  Expansion in reverse order
extends consecutive marked edges into a single increasing interval. -/
def contract : List ℕ → Word → Word
  | [], w => w
  | x::es,w => contract es (eraseNext x w)
def expand : List ℕ → Word → Word
  | [], w => w
  | x::es,w => insertNext x (expand es w)

theorem insert_eq {x : ℕ} {w : Word} (h : x∉w) : insertNext x w=w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    change grow x a ++ insertNext x l = _
    simp [grow,Ne.symm h.1,ih h.2]

theorem erase_eq {x : ℕ} {w : Word} (h : x+1∉w) : eraseNext x w=w := by
  apply List.filter_eq_self.mpr
  intro a ha
  simp only [decide_eq_true_eq]
  exact fun e => h (e ▸ ha)

theorem erase_insert {x : ℕ} {w : Word} (h : x+1∉w) : eraseNext x (insertNext x w)=w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    change eraseNext x (grow x a ++ insertNext x l) = _
    unfold eraseNext at ih ⊢
    rw [List.filter_append,ih h.2]
    by_cases eq : a=x <;> simp [grow,eq,Ne.symm h.1]

theorem insert_erase {x : ℕ} {w : Word} (hn : w.Nodup) (he : succession x w) :
    insertNext x (eraseNext x w)=w := by
  obtain ⟨l,r,rfl⟩ := he
  obtain ⟨_,ht,dis⟩ := List.nodup_append.mp hn
  have xr : x∉r := fun h => (List.nodup_cons.mp ht).1 (by simp [h])
  have nr : x+1∉r := (List.nodup_cons.mp (List.nodup_cons.mp ht).2).1
  have xl : x∉l := fun h => dis x h x (by simp) rfl
  have nl : x+1∉l := fun h => dis _ h _ (by simp) rfl
  have cut : eraseNext x (l++x::(x+1)::r)=l++x::r := by
    unfold eraseNext
    rw [List.filter_append]
    rw [show List.filter _ l=l from erase_eq nl]
    simp only [List.filter_cons]
    rw [show List.filter _ r=r from erase_eq nr]
    simp
  rw [cut]
  unfold insertNext
  simp [List.flatMap_append,List.flatMap_cons,grow,show l.flatMap (grow x)=l from insert_eq xl,
    show r.flatMap (grow x)=r from insert_eq xr]

theorem erase_preserves {d x : ℕ} {w : Word} (h : d<x) (hd : succession d w) :
    succession d (eraseNext x w) := by
  obtain ⟨l,r,rfl⟩ := hd
  refine ⟨eraseNext x l,eraseNext x r,?_⟩
  simp only [eraseNext,List.filter_append,List.filter_cons]
  simp [show d≠x+1 by omega,show d≠x by omega]

theorem insert_preserves {d x : ℕ} {w : Word} (h : d<x) (hd : succession d w) :
    succession d (insertNext x w) := by
  obtain ⟨l,r,rfl⟩ := hd
  by_cases eq : d+1=x
  · refine ⟨insertNext x l,(x+1)::insertNext x r,?_⟩
    simp [insertNext,List.flatMap_append,grow,eq,show d≠x by omega]
  · refine ⟨insertNext x l,insertNext x r,?_⟩
    simp [insertNext,List.flatMap_append,grow,eq,show d≠x by omega]

theorem insert_creates {x : ℕ} {w : Word} (h : x∈w) : succession x (insertNext x w) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨insertNext x l,insertNext x r,by simp [insertNext,List.flatMap_append,grow]⟩

theorem erase_mem {x y : ℕ} {w : Word} : y∈eraseNext x w ↔ y∈w ∧ y≠x+1 := by
  simp [eraseNext]

theorem erase_valid {E : List ℕ} {u : Word} {x : ℕ}
    (desc : (x::E).Pairwise (·>·)) (hu : ∀ e∈x::E, succession e u) :
    ∀ e∈E, succession e (eraseNext x u) := by
  intro e he
  exact erase_preserves ((List.pairwise_cons.mp desc).1 e he) (hu e (by simp [he]))

/-- Partial progress on fixed marks is an honest equivalence of whole permutation
fibers: every order of the surviving heads has a unique valid expansion. -/
def markedEquiv (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) :
    {w : Word // w.Perm u ∧ ∀ e∈E, succession e w} ≃ {v : Word // v.Perm (contract E u)} := by
  induction E generalizing u with
  | nil =>
    exact { toFun := fun w => ⟨w.val,w.property.1⟩
            invFun := fun v => ⟨v.val,v.property,by simp⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  | cons x es ih =>
    have ux : succession x u := hu x (by simp)
    have xm : x∈u := by obtain ⟨l,r,rfl⟩ := ux; simp
    have hx := (List.pairwise_cons.mp desc).1
    let A := eraseNext x u
    let recEquiv := ih A (List.pairwise_cons.mp desc).2 (hn.filter _) (erase_valid desc hu)
    let peel : {w : Word // w.Perm u ∧ ∀ e∈x::es, succession e w} ≃
        {v : Word // v.Perm A ∧ ∀ e∈es, succession e v} := {
      toFun := fun w => ⟨eraseNext x w.val,(w.property.1.filter _),erase_valid desc w.property.2⟩
      invFun := fun v => ⟨insertNext x v.val,by
        have perm := List.Perm.flatMap_right (grow x) v.property.1
        change (insertNext x v.val).Perm (insertNext x (eraseNext x u)) at perm
        rwa [insert_erase hn ux] at perm,by
        intro e he
        rcases List.mem_cons.mp he with rfl|h
        · apply insert_creates
          exact v.property.1.mem_iff.mpr (erase_mem.mpr ⟨xm,by omega⟩)
        · exact insert_preserves (hx _ h) (v.property.2 _ h)⟩
      left_inv := fun w => Subtype.ext (insert_erase (w.property.1.nodup_iff.mpr hn) (w.property.2 _ (by simp)))
      right_inv := fun v => Subtype.ext (erase_insert (fun h => (erase_mem.mp (v.property.1.mem_iff.mp h)).2 rfl)) }
    exact peel.trans recEquiv

end Vincular.Runs
