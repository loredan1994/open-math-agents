import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1
import Mathlib
/-!
# Pasting compatible embeddings of two finite triangle families

Adapted from the proof of PartialTriangulation.exists_glued in mccorvie/classification-of-surfaces, e3c7230fe78d7b056a415d9ecae6f77887046b32. Copyright 2026 ClassificationOfSurfaces contributors, Apache License 2.0.
-/

section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces

/-- The geometric realization of a finite family `F` of faces on a finite vertex type `V`: the
points of the standard simplex on `V` whose support lies inside some face of `F`.  For a face `t`
this carves out the geometric simplex spanned by `t`, so the realization is the finite union of
the geometric simplexes of `F`, glued along shared barycentric-coordinate faces. -/
def GeometricRealization (V : Type*) [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}

namespace GeometricRealization

variable {V : Type*} [Fintype V] {F : Finset (Finset V)}

theorem subset_stdSimplex : GeometricRealization V F ⊆ stdSimplex ℝ V :=
  fun _ hx => hx.1

theorem isClosed : IsClosed (GeometricRealization V F) := by
  have hrepr : GeometricRealization V F =
      stdSimplex ℝ V ∩ ⋃ t ∈ F, {x : V → ℝ | ∀ v ∉ t, x v = 0} := by
    ext x
    simp [GeometricRealization, Set.mem_iUnion]
  rw [hrepr]
  refine (isClosed_stdSimplex ℝ V).inter ?_
  refine Set.Finite.isClosed_biUnion F.finite_toSet ?_
  intro t _
  have hInter : {x : V → ℝ | ∀ v ∉ t, x v = 0} =
      ⋂ v ∈ {v : V | v ∉ t}, {x : V → ℝ | x v = 0} := by
    ext x
    simp
  rw [hInter]
  exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const

theorem isCompact : IsCompact (GeometricRealization V F) :=
  (isCompact_stdSimplex ℝ V).of_isClosed_subset isClosed subset_stdSimplex

instance : CompactSpace (GeometricRealization V F) :=
  isCompact_iff_compactSpace.mp isCompact

end GeometricRealization
end ClassificationOfSurfaces
end Topology
end LeanEval

end
open Set Topology LeanEval.Topology.ClassificationOfSurfaces

private theorem pasteFamilies (S : Type) [TopologicalSpace S] [T2Space S] (V : Type) [Fintype V] [DecidableEq V]
    (F₁ F₂ : Finset (Finset V)) (e₁ : GeometricRealization V F₁ → S) (e₂ : GeometricRealization V F₂ → S)
    (he₁ : IsEmbedding e₁) (he₂ : IsEmbedding e₂)
    (agree : ∀ x y, x.1 = y.1 ↔ e₁ x = e₂ y) :
    ∃ h : GeometricRealization V (F₁ ∪ F₂) → S, IsEmbedding h ∧
      Set.range h = Set.range e₁ ∪ Set.range e₂ ∧
      (∀ x y, x.1 = y.1 → h x = e₁ y) ∧ (∀ x y, x.1 = y.1 → h x = e₂ y) := by
  have hagree := fun x y => (agree x y).mp
  have hsep := fun x y => (agree x y).mpr
  classical
  -- the realization of the union family is the union of the realizations
  have hunion : ∀ x : V → ℝ, x ∈ GeometricRealization V (F₁ ∪ F₂) ↔
      x ∈ GeometricRealization V F₁ ∨ x ∈ GeometricRealization V F₂ := by
    intro x
    simp only [GeometricRealization, Set.mem_setOf_eq, Finset.mem_union]
    constructor
    · rintro ⟨hstd, t, ht | ht, hsupp⟩
      · exact Or.inl ⟨hstd, t, ht, hsupp⟩
      · exact Or.inr ⟨hstd, t, ht, hsupp⟩
    · rintro (⟨hstd, t, ht, hsupp⟩ | ⟨hstd, t, ht, hsupp⟩)
      · exact ⟨hstd, t, Or.inl ht, hsupp⟩
      · exact ⟨hstd, t, Or.inr ht, hsupp⟩
  -- the pasted embedding
  have hmem₂ : ∀ x : GeometricRealization V (F₁ ∪ F₂),
      (x : V → ℝ) ∉ GeometricRealization V F₁ → (x : V → ℝ) ∈ GeometricRealization V F₂ :=
    fun x hx => ((hunion x.1).mp x.2).resolve_left hx
  set glue : GeometricRealization V (F₁ ∪ F₂) → S := fun x =>
    if hx : (x : V → ℝ) ∈ GeometricRealization V F₁ then e₁ ⟨x.1, hx⟩
    else e₂ ⟨x.1, hmem₂ x hx⟩ with hglue
  -- the glued value is independent of the side used
  have hglue_left : ∀ (x : GeometricRealization V (F₁ ∪ F₂))
      (hx : (x : V → ℝ) ∈ GeometricRealization V F₁), glue x = e₁ ⟨x.1, hx⟩ := by
    intro x hx
    simp [hglue, hx]
  have hglue_right : ∀ (x : GeometricRealization V (F₁ ∪ F₂))
      (hx : (x : V → ℝ) ∈ GeometricRealization V F₂), glue x = e₂ ⟨x.1, hx⟩ := by
    intro x hx
    by_cases hx₁ : (x : V → ℝ) ∈ GeometricRealization V F₁
    · rw [hglue_left x hx₁]
      exact hagree ⟨x.1, hx₁⟩ ⟨x.1, hx⟩ rfl
    · simp [hglue, hx₁]
  -- injectivity
  have hinj : Function.Injective glue := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx : (x : V → ℝ) ∈ GeometricRealization V F₁ <;>
      by_cases hy : (y : V → ℝ) ∈ GeometricRealization V F₁
    · rw [hglue_left x hx, hglue_left y hy] at hxy
      exact Subtype.mk_eq_mk.mp (he₁.injective hxy)
    · rw [hglue_left x hx, hglue_right y (hmem₂ y hy)] at hxy
      exact hsep ⟨x.1, hx⟩ ⟨y.1, hmem₂ y hy⟩ hxy
    · rw [hglue_right x (hmem₂ x hx), hglue_left y hy] at hxy
      exact (hsep ⟨y.1, hy⟩ ⟨x.1, hmem₂ x hx⟩ hxy.symm).symm
    · rw [hglue_right x (hmem₂ x hx), hglue_right y (hmem₂ y hy)] at hxy
      exact Subtype.mk_eq_mk.mp (he₂.injective hxy)
  -- continuity via closed preimages: both restriction inclusions have compact images
  have hcont : Continuous glue := by
    rw [continuous_iff_isClosed]
    intro C hC
    -- describe the preimage as a union of two compact images
    have hdesc : glue ⁻¹' C =
        ((fun z : GeometricRealization V F₁ =>
          (⟨z.1, (hunion z.1).mpr (Or.inl z.2)⟩ : GeometricRealization V (F₁ ∪ F₂))) ''
            (e₁ ⁻¹' C)) ∪
        ((fun z : GeometricRealization V F₂ =>
          (⟨z.1, (hunion z.1).mpr (Or.inr z.2)⟩ : GeometricRealization V (F₁ ∪ F₂))) ''
            (e₂ ⁻¹' C)) := by
      ext x
      constructor
      · intro hx
        by_cases hx₁ : (x : V → ℝ) ∈ GeometricRealization V F₁
        · refine Or.inl ⟨⟨x.1, hx₁⟩, ?_, Subtype.ext rfl⟩
          rw [Set.mem_preimage, ← hglue_left x hx₁]
          exact hx
        · refine Or.inr ⟨⟨x.1, hmem₂ x hx₁⟩, ?_, Subtype.ext rfl⟩
          rw [Set.mem_preimage, ← hglue_right x (hmem₂ x hx₁)]
          exact hx
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · change glue _ ∈ C
          rw [hglue_left _ z.2]
          exact hz
        · change glue _ ∈ C
          rw [hglue_right _ z.2]
          exact hz
    rw [hdesc]
    have hcompact : ∀ (F : Finset (Finset V)) (e : GeometricRealization V F → S)
        (he : _root_.Topology.IsEmbedding e)
        (ι : GeometricRealization V F → GeometricRealization V (F₁ ∪ F₂))
        (hι : Continuous ι),
        IsCompact (ι '' (e ⁻¹' C)) := by
      intro F e he ι hιc
      exact ((hC.preimage he.continuous).isCompact).image hιc
    refine IsClosed.union ?_ ?_
    · exact (hcompact F₁ e₁ he₁ _
        (Continuous.subtype_mk continuous_subtype_val _)).isClosed
    · exact (hcompact F₂ e₂ he₂ _
        (Continuous.subtype_mk continuous_subtype_val _)).isClosed

  refine ⟨glue, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, ?_, ?_⟩
  · -- the support is the union of the two images
    apply Set.Subset.antisymm
    · rintro y ⟨x, rfl⟩
      by_cases hx : (x : V → ℝ) ∈ GeometricRealization V F₁
      · exact Or.inl ⟨⟨x.1, hx⟩, (hglue_left x hx).symm⟩
      · exact Or.inr ⟨⟨x.1, hmem₂ x hx⟩, (hglue_right x (hmem₂ x hx)).symm⟩
    · rintro y (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨⟨x.1, (hunion x.1).mpr (Or.inl x.2)⟩, hglue_left _ x.2⟩
      · exact ⟨⟨x.1, (hunion x.1).mpr (Or.inr x.2)⟩, hglue_right _ x.2⟩

  · rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    change x = y at heq
    subst y
    exact hglue_left ⟨x, hx⟩ hy
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    change x = y at heq
    subst y
    exact hglue_right ⟨x, hx⟩ hy

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1.H2 := @pasteFamilies
