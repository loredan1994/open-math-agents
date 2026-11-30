import FinalShapes

/-! A hash-guided lookup with final equality check for finite shape dictionaries. -/
namespace HardinShapeCert
open HardinLattice Finset

def stamp (s : Animal) : ℕ := ∑ p ∈ s, 2^(9*p.1.toNat+p.2.toNat)

inductive Tree where
  | empty
  | node (k : ℕ) (s : Animal) (l r : Tree)

def Tree.items : Tree → List Animal
  | .empty => []
  | .node _ s l r => s::(l.items++r.items)

def Tree.has (s : Animal) (k : ℕ) : Tree → Bool
  | .empty => false
  | .node a t l r =>
    if k<a then l.has s k else if a<k then r.has s k else decide (s=t)

theorem Tree.sound {s : Animal} {k : ℕ} {t : Tree} (h : t.has s k=true) : s∈t.items := by
  induction t with
  | empty => contradiction
  | node a u l r hl hr =>
    unfold Tree.has at h
    split at h
    · simp [Tree.items,hl h]
    · split at h
      · simp [Tree.items,hr h]
      · simp_all [Tree.items]

def goodNext (t : Tree) (onlyPaired : Bool) (s : Animal) : Prop :=
  ∀ u ∈ next s, (onlyPaired=true → paired u) → t.has u (stamp u)=true

instance (t : Tree) (p : Bool) (s : Animal) : Decidable (goodNext t p s) := by
  unfold goodNext; infer_instance

theorem coverNext (src dest : Tree) (onlyPaired : Bool) {S : Finset Animal}
    (old : ∀ s∈S, s∈src.items) (cert : ∀ s∈src.items, goodNext dest onlyPaired s)
    {s : Animal} (hs : s∈S.biUnion next) (hp : onlyPaired=true → paired s) : s∈dest.items := by
  obtain ⟨p,hp',hq⟩ := mem_biUnion.mp hs
  exact Tree.sound (cert p (old p hp') s hq hp)

end HardinShapeCert
#print axioms HardinShapeCert.coverNext
