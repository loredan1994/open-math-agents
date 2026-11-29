import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-! Straightening the marked graph and filling its triangular faces. -/
open Set Function Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let Y (b : Bool) := {p : E | b=true → 0≤p 0}
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  let PL {I : Type} [Fintype I] (G : Finset (Finset I)) (f : X I G → E) (M : Finset (I → ℝ)) :=
    ∀ t ∈ G, ∀ d ⊆ t, d.card ≤ 2 → ∀ a z : X I G, On d a → On d z →
      Disjoint (openSegment ℝ a.1 z.1) (M : Set (I → ℝ)) →
      ∃ A : (I → ℝ) →ᵃ[ℝ] E, ∀ y : X I G, y.1 ∈ segment ℝ a.1 z.1 → f y = A y.1
  ∀ (b : Bool) {I : Type} [Fintype I] [DecidableEq I] (G : Finset (Finset I)) (g : X I G → Y b),
    (∀ t ∈ G, t.card=3) → IsEmbedding g → reg G {y | b=true ∧ (g y).1 0=0} →
    ∃ (h : Y b ≃ₜ Y b) (M : Finset (I → ℝ)),
      (∀ z, (b=true ∧ (h z).1 0=0) ↔ (b=true ∧ z.1 0=0)) ∧ PL G (fun y => (h (g y)).1) M

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let PL {I : Type} [Fintype I] (G : Finset (Finset I)) (f : X I G → E) (M : Finset (I → ℝ)) :=
    ∀ t ∈ G, ∀ d ⊆ t, d.card ≤ 2 → ∀ a z : X I G, On d a → On d z →
      Disjoint (openSegment ℝ a.1 z.1) (M : Set (I → ℝ)) →
      ∃ A : (I → ℝ) →ᵃ[ℝ] E, ∀ y : X I G, y.1 ∈ segment ℝ a.1 z.1 → f y = A y.1
  ∀ {I : Type} [Fintype I] [DecidableEq I] (G : Finset (Finset I)) (f : X I G → E) (M : Finset (I → ℝ)),
    (∀ t ∈ G, t.card=3) → IsEmbedding f → PL G f M →
    ∃ S : Finset (Fin 3 → E), (∀ t ∈ S, AffineIndependent ℝ t) ∧
      (⋃ t ∈ S, convexHull ℝ (range t)) = range f

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let Y (b : Bool) := {p : E | b=true → 0≤p 0}
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  ∀ (b : Bool) (K : Set E), IsCompact K →
    ∃ (e : Y b ≃ₜ D b) (c : ℝ), 0<c ∧ (∀ p, (e p).1 0=0 ↔ p.1 0=0) ∧
      ∀ p : Y b, p.1 ∈ K → (e p).1 = c • p.1

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro graph fill radial b I fi di G g hG hg hB
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let Y := {p : E | b=true → 0≤p 0}
  let D := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let X := {x : I → ℝ | x ∈ stdSimplex ℝ I ∧ ∃ t ∈ G, ∀ i ∉ t, x i = 0}
  obtain ⟨e,_,_,axis0,_⟩ := radial b ∅ isCompact_empty
  let g' (y : X) : Y := e.symm (g y)
  have hg' : IsEmbedding g' := e.symm.isEmbedding.comp hg
  have axis' (y : X) : (g' y).1 0=0 ↔ (g y).1 0=0 := by
    have ha := axis0 (g' y)
    change (e (e.symm (g y))).1 0=0 ↔ _ at ha
    rw [e.apply_symm_apply] at ha
    exact ha.symm
  obtain ⟨k,M,axis,mark⟩ := graph b G g' hG hg' (by simpa only [axis'] using hB)
  let f (y : X) : E := (k (g' y)).1
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (k.isEmbedding.comp hg')
  obtain ⟨S,indep,eq⟩ := fill G f M hG hf mark
  have comp : IsCompact (range f) := eq ▸ S.finite_toSet.isCompact_biUnion
    (fun t _ => (finite_range t).isCompact_convexHull ℝ)
  obtain ⟨j,c,hc,axis1,hj⟩ := radial b (range f) comp
  let h := (e.symm.trans k).trans j
  let a : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfUnit (Units.mk0 c hc.ne')).toAffineEquiv
  have flat (y : X) : (h (g y)).1 = a (f y) := hj (k (g' y)) (mem_range_self _)
  refine ⟨h,S.image (fun t => a ∘ t),M,?_,?_,?_,?_⟩
  · intro p
    change (b=true ∧ (j (k (e.symm p))).1 0=0) ↔ _
    rw [axis1,axis]
    have ha := axis0 (e.symm p)
    rw [e.apply_symm_apply] at ha
    rw [ha]
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact a.affineIndependent_iff.mpr (indep s hs)
  · rw [show (fun y => (h (g y)).1) = a ∘ f from funext flat,range_comp,←eq]
    ext p
    simp only [mem_iUnion,exists_prop,Finset.mem_image,image_iUnion]
    constructor
    · rintro ⟨t,⟨s,hs,rfl⟩,hp⟩
      refine ⟨s,hs,?_⟩
      change p ∈ a.toAffineMap '' _
      rwa [AffineMap.image_convexHull,←range_comp]
    · rintro ⟨t,ht,hp⟩
      refine ⟨a ∘ t,⟨t,ht,rfl⟩,?_⟩
      change p ∈ a.toAffineMap '' _ at hp
      rwa [AffineMap.image_convexHull,←range_comp] at hp
  · intro t ht d hd h2 x z hx hz hM
    obtain ⟨F,hF⟩ := mark t ht d hd h2 x z hx hz hM
    refine ⟨a.toAffineMap.comp F,fun y hy => (flat y).trans (congrArg a (hF y hy))⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
