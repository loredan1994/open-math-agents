import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib

/-!
# Identifying the two triangulations along their marked edges

The fan in H1 supplies shared vertex labels, realizes every marked planar vertex on the
old seam, and makes the marked exterior vertices of each fan triangle lie on a single
old seam face. H2 compares the barycentric coordinates on the resulting common edges.
H3 supplies the planar coordinate homeomorphism and its segment supports. H4 transports
coordinates and marked boundary faces along an injection of vertex types.
-/
open Set Function
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let Reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  let S {V : Type} [Fintype V] F (P : Finset (Finset V)) := {x : X V F | ∃ d ∈ P, On d x}
  let g {V : Type} [Fintype V] (k : V → E) {F} (x : X V F) := ∑ i, x.1 i • k i
  let used {Z : Type} (L : Finset (Finset Z)) := {z | ∃ t ∈ L, z ∈ t}
  ∀ {V Z : Type} [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z] F P (k : V → E) (B : Set (X V F)) (r : Z → E) (L : Finset (Finset Z)),
    (∀ t ∈ F, t.card = 3) → (∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t) → Reg F B → Injective r → InjOn (g k) (S F P) →
    (∀ p ∈ S F P, ∀ i, p.1 = Pi.single i 1 → ∃ z ∈ used L, r z = k i) →
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (C : Finset (Finset U)) (q : U → X V F) (u : X U C ≃ₜ X V F)
      (W : Type) (_ : Fintype W) (a : U ↪ W) (b : Z ↪ W),
      Injective q ∧ (∀ s ∈ C, s.card = 3) ∧ (∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j) ∧ Reg C (u ⁻¹' B) ∧
      (∀ s ∈ C, (∃ w ∈ s, q w ∈ S F P) → ∃ d ∈ P, ∀ w ∈ s, q w ∈ S F P → On d (q w)) ∧ (∀ w z, a w = b z ↔ q w ∈ S F P ∧ g k (q w) = r z) ∧ (∀ w, q w ∈ S F P → ∃ z ∈ used L, a w = b z) ∧ (∀ p ∈ S F P, ∀ z ∈ used L, g k p = r z → ∃ w, q w = p ∧ a w = b z ∧ ∃ s ∈ C, w ∈ s)

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let S {V : Type} [Fintype V] F (P : Finset (Finset V)) := {x : X V F | ∃ d ∈ P, On d x}
  let g {V : Type} [Fintype V] (k : V → E) {F} (x : X V F) := ∑ i, x.1 i • k i
  let used {Z : Type} (L : Finset (Finset Z)) := {z | ∃ t ∈ L, z ∈ t}
  let push {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (f : V → ℝ) (w : W) := ∑ i, if e i = w then f i else 0
  ∀ {V Z U W : Type} [Fintype V] [Fintype Z] [Fintype U] [DecidableEq W] F P (k : V → E)
    (r : Z → E) L C (q : U → X V F) (u : X U C ≃ₜ X V F) (a : U ↪ W) (b : Z ↪ W),
    (∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t) → InjOn (g k) (S F P) → Injective (g r (F := L)) → Injective q → (∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j) →
    (∀ s ∈ C, (∃ w ∈ s, q w ∈ S F P) → ∃ d ∈ P, ∀ w ∈ s, q w ∈ S F P → On d (q w)) → (∀ w z, a w = b z ↔ q w ∈ S F P ∧ g k (q w) = r z) → (∀ w, q w ∈ S F P → ∃ z ∈ used L, a w = b z) → (∀ p ∈ S F P, ∀ z ∈ used L, g k p = r z → ∃ w, q w = p ∧ a w = b z ∧ ∃ s ∈ C, w ∈ s) →
    (∀ i j (y : X Z L), g r y ∈ segment ℝ (k i) (k j) → ∀ z, y.1 z ≠ 0 → r z ∈ segment ℝ (k i) (k j)) →
    ∀ x (y : X Z L), push a x.1 = push b y.1 ↔ u x ∈ S F P ∧ g k (u x) = g r y

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let Reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  let g {V : Type} [Fintype V] (k : V → E) {F} (x : X V F) := ∑ i, x.1 i • k i
  let face {V : Type} (p : V → E) (t : Finset V) := convexHull ℝ (p '' (t : Set V))
  let A {V : Type} (p : V → E) (L : Finset (Finset V)) := ⋃ t ∈ L, face p t
  ∀ {V Z : Type} [Fintype Z] [DecidableEq Z] (k : V → E) (r : Z → E) (L : Finset (Finset Z)),
    Injective r → (∀ t ∈ L, t.card = 3) → (∀ t ∈ L, AffineIndependent ℝ fun z : t ↦ r z) →
    (∀ s ∈ L, ∀ t ∈ L, face r s ∩ face r t = face r (s ∩ t)) → A r L ⊆ {p | 0 ≤ p 0} →
    (∀ i j p, p ∈ segment ℝ (k i) (k j) → p ∈ A r L → ∃ t ∈ L, ∃ s ⊆ t, s.Nonempty ∧ s.card ≤ 2 ∧
      p ∈ face r s ∧ ∀ z ∈ s, r z ∈ segment ℝ (k i) (k j)) →
    ∃ v : X Z L ≃ₜ A r L, (∀ y, (v y).1 = g r y) ∧ Reg L {y | (v y).1 0 = 0} ∧
      ∀ i j (y : X Z L), g r y ∈ segment ℝ (k i) (k j) → ∀ z, y.1 z ≠ 0 → r z ∈ segment ℝ (k i) (k j)

def H4 : Prop :=
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let Reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  let push {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (f : V → ℝ) (w : W) := ∑ i, if e i = w then f i else 0
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : V ↪ W) (F : Finset (Finset V)),
    let T := F.image (fun t ↦ t.map e)
    ∃ h : X W T ≃ₜ X V F, (∀ x, x.1 = push e (h x).1) ∧ ∀ B, Reg F B → Reg T (h ⁻¹' B)

theorem main : H1 → H2 → H3 → H4 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H2 := by
  intro fan matchCoords plane relabel V vf vd F P k B Z zf zd r L hc hp hB hm lines half maps uniq
  classical
  obtain ⟨hinj,hcard,haff,hinter⟩ := hm
  obtain ⟨v, eval, axis, support⟩ := plane k r L hinj hcard haff hinter half lines
  have old : ∀ (p : {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}),
      (∃ d ∈ P, ∀ i ∉ d, p.1 i = 0) → ∀ i, p.1 = Pi.single i 1 →
        ∃ z, (∃ t ∈ L, z ∈ t) ∧ r z = k i := by
    intro p hs i hi
    have hpos := maps p hs
    change ∑ j, p.1 j • k j ∈ _ at hpos
    have hpoint : (∑ j, p.1 j • k j) = k i := by simp [hi]
    rw [hpoint] at hpos
    obtain ⟨t,ht,s,hst,⟨z,hz⟩,-,-,hall⟩ := lines i i (k i) (by simp) hpos
    exact ⟨z,⟨t,ht,hst hz⟩, by simpa using hall z hz⟩
  obtain ⟨U,uf,ud,C,q,u,W,wf,a,b,hq,hC,hu,reg,full,ident,total,hits⟩ :=
    fan F P k B r L hc hp hB hinj uniq old
  let wd : DecidableEq W := Classical.decEq W
  have vinj : Injective (fun (y : {y : Z → ℝ | y ∈ stdSimplex ℝ Z ∧ ∃ t ∈ L, ∀ j ∉ t, y j = 0}) ↦ ∑ z, y.1 z • r z) := by
    intro y y' h
    apply v.injective
    exact Subtype.ext ((eval y).trans (h.trans (eval y').symm))
  have compat := matchCoords F P k r L C q u a b hp uniq vinj hq hu full ident total hits support
  obtain ⟨ou, hout, rb⟩ := relabel a C
  obtain ⟨iv, hin, ri⟩ := relabel b L
  refine ⟨W,wf,wd,C.image (fun s ↦ s.map a), L.image (fun s ↦ s.map b),
    ou.trans u, iv.trans v, ?_, ?_, rb _ reg, ri _ axis⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      simpa only [Finset.card_map] using hC t ht
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      simpa only [Finset.card_map] using hcard t ht
  · intro x y
    rw [hout x, hin y, compat]
    change _ ∧ _ = _ ↔ _ ∧ _ = (v (iv y)).1
    rw [eval]
    rfl

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1
