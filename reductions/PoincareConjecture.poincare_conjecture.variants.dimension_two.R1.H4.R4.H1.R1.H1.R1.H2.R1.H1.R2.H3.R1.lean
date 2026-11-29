import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
# Inserting the marked seam in the planar subdivision

H1 cuts a given triangulation along the segments between finitely many marked points.
Every point of each segment inside the support lies on an edge or vertex contained in the
segment. H2 is the exterior extension and vertex identification once the planar side
has this property. The proof transports the planar homeomorphism along equality of supports.
-/
open Set Function
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let face {V : Type} (p : V → E) (t : Finset V) := convexHull ℝ (p '' (t : Set V))
  let carrier {V : Type} (p : V → E) (T : Finset (Finset V)) := ⋃ t ∈ T, face p t
  let mesh {V : Type} [DecidableEq V] (p : V → E) (T : Finset (Finset V)) :=
    Function.Injective p ∧ (∀ t ∈ T, t.card = 3) ∧
      (∀ t ∈ T, AffineIndependent ℝ (fun v : t => p v)) ∧
      (∀ s ∈ T, ∀ t ∈ T, face p s ∩ face p t = face p (s ∩ t))
  let rep {V : Type} (p : V → E) (F : Finset (Finset V)) (a b : E) := ∀ x ∈ segment ℝ a b, x ∈ carrier p F →
    ∃ t ∈ F, ∃ s ⊆ t, s.Nonempty ∧ s.card ≤ 2 ∧ x ∈ face p s ∧ ∀ v ∈ s, p v ∈ segment ℝ a b
  ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] (k : I → E) (p : V → E) (F : Finset (Finset V)), mesh p F →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (q : W → E) (T : Finset (Finset W)),
      mesh q T ∧ carrier q T = carrier p F ∧ (∀ t ∈ T, ∃ u ∈ F, face q t ⊆ face p u) ∧ ∀ i j, rep q T (k i) (k j)

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let face {V : Type} (p : V → E) (t : Finset V) := convexHull ℝ (p '' (t : Set V))
  let carrier {V : Type} (p : V → E) (T : Finset (Finset V)) := ⋃ t ∈ T, face p t
  let mesh {V : Type} [DecidableEq V] (p : V → E) (T : Finset (Finset V)) :=
    Injective p ∧ (∀ t ∈ T, t.card = 3) ∧
      (∀ t ∈ T, AffineIndependent ℝ fun v : t => p v) ∧
      (∀ s ∈ T, ∀ t ∈ T, face p s ∩ face p t = face p (s ∩ t))
  let linesOn {V : Type} (p : V → E) (F : Finset (Finset V)) (a b : E) := ∀ x ∈ segment ℝ a b, x ∈ carrier p F →
    ∃ t ∈ F, ∃ s ⊆ t, s.Nonempty ∧ s.card ≤ 2 ∧ x ∈ face p s ∧ ∀ v ∈ s, p v ∈ segment ℝ a b
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
    {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  let On {V : Type} [Fintype V] {F : Finset (Finset V)} (s : Finset V) (x : X V F) := ∀ v ∉ s, x.1 v = 0
  let S {V : Type} [Fintype V] (F P : Finset (Finset V)) := {x : X V F | ∃ d ∈ P, On d x}
  let draw {V : Type} [Fintype V] (k : V → E) {F : Finset (Finset V)} (x : X V F) := ∑ v, x.1 v • k v
  let Reg {V : Type} [Fintype V] (F : Finset (Finset V)) (B : Set (X V F)) :=
    ∀ t ∈ F, ∃ b : Finset V, b ⊆ t ∧ b.card ≤ 2 ∧ ∀ x : X V F, On t x → (x ∈ B ↔ On b x)
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F P : Finset (Finset V)) (k : V → E) (B : Set (X V F))
      {Z : Type} [Fintype Z] [DecidableEq Z] (r : Z → E) (L : Finset (Finset Z)),
    (∀ t ∈ F, t.card = 3) → (∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t) → Reg F B → mesh r L → (∀ i j, linesOn r L (k i) (k j)) →
    carrier r L ⊆ {z | 0 ≤ z 0} → (∀ x ∈ S F P, draw k x ∈ carrier r L) →
    InjOn (draw k) (S F P) →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C G : Finset (Finset W))
      (u : X W C ≃ₜ X V F) (v : X W G ≃ₜ carrier r L),
      (∀ s ∈ C ∪ G, s.card = 3) ∧
      (∀ x y, x.1 = y.1 ↔ u x ∈ S F P ∧ draw k (u x) = (v y).1) ∧
      Reg C (u ⁻¹' B) ∧ Reg G {y | (v y).1 0 = 0}

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2.H3 := by
  intro mark attach V vf vd F P k B Z zf zd r L card edges hB oldMesh half maps unique
  obtain ⟨W, wf, wd, q, T, newMesh, same, _, lines⟩ := mark k r L oldMesh
  obtain ⟨Q, qf, qd, C, G, u, v, hcard, hjoin, hregular, haxis⟩ :=
    attach F P k B q T card edges hB newMesh lines (same.le.trans half)
      (fun x hx => same.ge (maps x hx)) unique
  exact ⟨Q, qf, qd, C, G, u, v.trans (Homeomorph.setCongr same), hcard, hjoin, hregular, haxis⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1
