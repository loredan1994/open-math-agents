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

/- Copyright (c) 2026 ClassificationOfSurfaces contributors. Apache 2.0 source e3c7230fe78d7b056a415d9ecae6f77887046b32, amended for Lean 4.33.1. -/
section
/- GeometricTriangulation -/
theorem IsPreconnected.transGen_of_finite_iUnion
    {α ι : Type*} [TopologicalSpace α] [Finite ι] {s : ι → Set α}
    (hs : IsPreconnected (⋃ n, s n)) (hs' : ∀ i, IsClosed (s i))
    (i j : ι) (hi : (s i).Nonempty) (hj : (s j).Nonempty) :
    Relation.TransGen (fun a b ↦ (s a ∩ s b).Nonempty) i j := by
  by_contra hij
  let R := fun a b : ι ↦ (s a ∩ s b).Nonempty
  let S : Set ι := {k | Relation.TransGen R i k}
  let U : Set α := ⋃ k ∈ S, s k
  let V : Set α := ⋃ k ∈ Sᶜ, s k
  have hUclosed : IsClosed U := by
    exact Set.toFinite S |>.isClosed_biUnion fun k _ ↦ hs' k
  have hVclosed : IsClosed V := by
    exact Set.toFinite Sᶜ |>.isClosed_biUnion fun k _ ↦ hs' k
  have hsplit : (⋃ n, s n) = U ∪ V := iSup_split s (· ∈ S)
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    simp only [Set.mem_iUnion, exists_prop, Set.mem_compl_iff, U, V] at hxU hxV
    obtain ⟨k, hk, hxk⟩ := hxU
    obtain ⟨l, hl, hxl⟩ := hxV
    exact hl (hk.tail ⟨x, hxk, hxl⟩)
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hiS : i ∈ S := Relation.TransGen.single ⟨a, ha, ha⟩
  have haU : a ∈ U := Set.mem_iUnion₂_of_mem hiS ha
  have hjS : j ∉ S := hij
  have hbV : b ∈ V := Set.mem_iUnion₂_of_mem hjS hb
  have hcover : (⋃ n, s n) ⊆ Vᶜ ∪ Uᶜ := by
    intro x hx
    rcases hsplit.le hx with hxU | hxV
    · exact Or.inl (fun hxV ↦ Set.disjoint_left.mp hUV hxU hxV)
    · exact Or.inr (fun hxU ↦ Set.disjoint_left.mp hUV hxU hxV)
  have hUne : ((⋃ n, s n) ∩ Vᶜ).Nonempty :=
    ⟨a, Set.mem_iUnion_of_mem i ha,
      fun haV ↦ Set.disjoint_left.mp hUV haU haV⟩
  have hVne : ((⋃ n, s n) ∩ Uᶜ).Nonempty :=
    ⟨b, Set.mem_iUnion_of_mem j hb,
      fun hbU ↦ Set.disjoint_left.mp hUV hbU hbV⟩
  obtain ⟨x, hxall, hxV, hxU⟩ := hs Vᶜ Uᶜ
    hVclosed.isOpen_compl hUclosed.isOpen_compl hcover hUne hVne
  rcases hsplit.le hxall with hxU' | hxV'
  · exact hxU hxU'
  · exact hxV hxV'
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
def GeometricRealization (V : Type*) [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
def GeometricFace (V : Type*) [Fintype V] (t : Finset V) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∀ v ∉ t, x v = 0}
namespace GeometricFace
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem inter (t u : Finset V) :
    GeometricFace V t ∩ GeometricFace V u = GeometricFace V (t ∩ u) := by
  ext x
  constructor
  · rintro ⟨⟨hx, ht⟩, _, hu⟩
    refine ⟨hx, ?_⟩
    intro v hv
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv | hv
    · exact ht v hv
    · exact hu v hv
  · rintro ⟨hx, htu⟩
    refine ⟨⟨hx, ?_⟩, hx, ?_⟩
    · intro v hv
      exact htu v (fun hmem => hv (Finset.mem_inter.mp hmem).1)
    · intro v hv
      exact htu v (fun hmem => hv (Finset.mem_inter.mp hmem).2)
omit [DecidableEq V] in
theorem nonempty_iff (t : Finset V) :
    (GeometricFace V t).Nonempty ↔ t.Nonempty := by
  classical
  constructor
  · rintro ⟨x, hxstd, hxsupp⟩
    by_contra ht
    have ht' : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    have hxzero : x = 0 := by
      funext v
      exact hxsupp v (by simp [ht'])
    rw [hxzero] at hxstd
    norm_num [stdSimplex] at hxstd
  · rintro ⟨v, hv⟩
    refine ⟨Pi.single v 1, single_mem_stdSimplex ℝ v, ?_⟩
    intro w hw
    by_cases hwv : w = v
    · subst w
      exact (hw hv).elim
    · simp [hwv]
omit [DecidableEq V] in
theorem isClosed (t : Finset V) :
    IsClosed (GeometricFace V t) := by
  classical
  have hrepr : GeometricFace V t =
      stdSimplex ℝ V ∩ ⋂ v ∈ {v : V | v ∉ t}, {x : V → ℝ | x v = 0} := by
    ext x
    simp [GeometricFace]
  rw [hrepr]
  exact (isClosed_stdSimplex ℝ V).inter
    (isClosed_biInter fun v _ ↦ isClosed_eq (continuous_apply v) continuous_const)
end GeometricFace
namespace GeometricRealization
variable {V : Type*} [Fintype V] {F : Finset (Finset V)}
theorem eq_biUnion_geometricFace :
    GeometricRealization V F = ⋃ t ∈ F, GeometricFace V t := by
  ext x
  simp [GeometricRealization, GeometricFace]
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
theorem eq_empty_of_no_faces : GeometricRealization V (∅ : Finset (Finset V)) = ∅ := by
  ext x
  simp [GeometricRealization]
instance : IsEmpty (GeometricRealization V (∅ : Finset (Finset V))) :=
  Set.isEmpty_coe_sort.mpr eq_empty_of_no_faces
end GeometricRealization
namespace TriangleFamily
variable {Vertex : Type*} [DecidableEq Vertex]
abbrev Face (faces : Finset (Finset Vertex)) :=
  {t : Finset Vertex // t ∈ faces}
def edges (faces : Finset (Finset Vertex)) : Finset (Finset Vertex) :=
  faces.biUnion fun t => t.powersetCard 2
def FaceAdjacent (faces : Finset (Finset Vertex)) (f g : Face faces) : Prop :=
  ∃ e : Finset Vertex, e.card = 2 ∧ e ⊆ f.1 ∧ e ⊆ g.1
def FaceAdjacentAtVertex (faces : Finset (Finset Vertex)) (v : Vertex)
    (f g : Face faces) : Prop :=
  ∃ e : Finset Vertex, e.card = 2 ∧ v ∈ e ∧ e ⊆ f.1 ∧ e ⊆ g.1
def FaceIntersects (faces : Finset (Finset Vertex)) (f g : Face faces) : Prop :=
  (f.1 ∩ g.1).Nonempty
omit [DecidableEq Vertex] in
theorem faceAdjacent_symm {faces : Finset (Finset Vertex)} {f g : Face faces}
    (h : FaceAdjacent faces f g) : FaceAdjacent faces g f := by
  rcases h with ⟨e, hecard, hef, heg⟩
  exact ⟨e, hecard, heg, hef⟩
omit [DecidableEq Vertex] in
theorem faceAdjacentAtVertex_symm
    {faces : Finset (Finset Vertex)} {v : Vertex} {f g : Face faces}
    (h : FaceAdjacentAtVertex faces v f g) :
    FaceAdjacentAtVertex faces v g f := by
  rcases h with ⟨e, hecard, hve, hef, heg⟩
  exact ⟨e, hecard, hve, heg, hef⟩
omit [DecidableEq Vertex] in
theorem faceAdjacent_of_faceAdjacentAtVertex
    {faces : Finset (Finset Vertex)} {v : Vertex} {f g : Face faces}
    (h : FaceAdjacentAtVertex faces v f g) :
    FaceAdjacent faces f g := by
  rcases h with ⟨e, hecard, _hve, hef, heg⟩
  exact ⟨e, hecard, hef, heg⟩
omit [DecidableEq Vertex] in
theorem mem_left_of_faceAdjacentAtVertex
    {faces : Finset (Finset Vertex)} {v : Vertex} {f g : Face faces}
    (h : FaceAdjacentAtVertex faces v f g) : v ∈ f.1 := by
  rcases h with ⟨e, _hecard, hve, hef, _heg⟩
  exact hef hve
omit [DecidableEq Vertex] in
theorem mem_right_of_faceAdjacentAtVertex
    {faces : Finset (Finset Vertex)} {v : Vertex} {f g : Face faces}
    (h : FaceAdjacentAtVertex faces v f g) : v ∈ g.1 := by
  rcases h with ⟨e, _hecard, hve, _hef, heg⟩
  exact heg hve
theorem card_inter_le_one_of_not_faceAdjacent
    {faces : Finset (Finset Vertex)} {f g : Face faces}
    (h : ¬ FaceAdjacent faces f g) :
    (f.1 ∩ g.1).card ≤ 1 := by
  by_contra hcard
  have htwo : 2 ≤ (f.1 ∩ g.1).card := by omega
  obtain ⟨e, heSub, heCard⟩ := Finset.exists_subset_card_eq htwo
  apply h
  exact ⟨e, heCard, heSub.trans Finset.inter_subset_left,
    heSub.trans Finset.inter_subset_right⟩
omit [DecidableEq Vertex] in
theorem reflTransGen_faceAdjacent_symm {faces : Finset (Finset Vertex)}
    {f g : Face faces} (h : Relation.ReflTransGen (FaceAdjacent faces) f g) :
    Relation.ReflTransGen (FaceAdjacent faces) g f := by
  apply Relation.ReflTransGen.mono (fun _ _ hab => faceAdjacent_symm hab)
  exact h.swap
omit [DecidableEq Vertex] in
theorem reflTransGen_faceAdjacent_of_faceAdjacentAtVertex
    {faces : Finset (Finset Vertex)} {v : Vertex} {f g : Face faces}
    (h : Relation.ReflTransGen (FaceAdjacentAtVertex faces v) f g) :
    Relation.ReflTransGen (FaceAdjacent faces) f g := by
  apply Relation.ReflTransGen.mono
    (fun _ _ hab => faceAdjacent_of_faceAdjacentAtVertex hab)
  exact h
omit [DecidableEq Vertex] in
theorem reflTransGen_faceAdjacentAtVertex_symm
    {faces : Finset (Finset Vertex)} {v : Vertex} {f g : Face faces}
    (h : Relation.ReflTransGen (FaceAdjacentAtVertex faces v) f g) :
    Relation.ReflTransGen (FaceAdjacentAtVertex faces v) g f := by
  apply Relation.ReflTransGen.mono
    (fun _ _ hab => faceAdjacentAtVertex_symm hab)
  exact h.swap
omit [DecidableEq Vertex] in
theorem mem_of_reflTransGen_faceAdjacentAtVertex
    {faces : Finset (Finset Vertex)} {v : Vertex} {f g : Face faces}
    (hvf : v ∈ f.1)
    (h : Relation.ReflTransGen (FaceAdjacentAtVertex faces v) f g) :
    v ∈ g.1 := by
  induction h with
  | refl => exact hvf
  | tail _h hstep _ih => exact mem_right_of_faceAdjacentAtVertex hstep
def IsDualConnected (faces : Finset (Finset Vertex)) : Prop :=
  ∀ f g : Face faces, Relation.ReflTransGen (FaceAdjacent faces) f g
def IsVertexStarConnected (faces : Finset (Finset Vertex)) : Prop :=
  ∀ (v : Vertex) (f g : Face faces), v ∈ f.1 → v ∈ g.1 →
    Relation.ReflTransGen (FaceAdjacent faces) f g
def IsStrongVertexStarConnected (faces : Finset (Finset Vertex)) : Prop :=
  ∀ (v : Vertex) (f g : Face faces), v ∈ f.1 → v ∈ g.1 →
    Relation.ReflTransGen (FaceAdjacentAtVertex faces v) f g
omit [DecidableEq Vertex] in
theorem IsStrongVertexStarConnected.isVertexStarConnected
    {faces : Finset (Finset Vertex)}
    (hstar : IsStrongVertexStarConnected faces) :
    IsVertexStarConnected faces := by
  intro v f g hvf hvg
  exact reflTransGen_faceAdjacent_of_faceAdjacentAtVertex
    (hstar v f g hvf hvg)
section Geometric
variable [Fintype Vertex]
theorem geometricFace_inter_nonempty_iff
    {faces : Finset (Finset Vertex)} (f g : Face faces) :
    (GeometricFace Vertex f.1 ∩ GeometricFace Vertex g.1).Nonempty ↔
      FaceIntersects faces f g := by
  rw [GeometricFace.inter]
  simpa [FaceIntersects] using GeometricFace.nonempty_iff (f.1 ∩ g.1)
theorem isFaceIntersectionConnected_of_isPreconnected
    {faces : Finset (Finset Vertex)}
    (hface : ∀ f : Face faces, f.1.Nonempty)
    (hpre : IsPreconnected (GeometricRealization Vertex faces)) :
    ∀ f g : Face faces,
      Relation.ReflTransGen (FaceIntersects faces) f g := by
  have hunion :
      GeometricRealization Vertex faces =
        ⋃ f : Face faces, GeometricFace Vertex f.1 := by
    ext x
    simp [GeometricRealization, GeometricFace]
  have hpre' :
      IsPreconnected (⋃ f : Face faces, GeometricFace Vertex f.1) := by
    rw [← hunion]
    exact hpre
  intro f g
  have hchain := hpre'.transGen_of_finite_iUnion
    (fun f : Face faces ↦ GeometricFace.isClosed f.1) f g
    ((GeometricFace.nonempty_iff f.1).2 (hface f))
    ((GeometricFace.nonempty_iff g.1).2 (hface g))
  exact (Relation.ReflTransGen.mono
    (r := fun a b : Face faces ↦
      (GeometricFace Vertex a.1 ∩ GeometricFace Vertex b.1).Nonempty)
    (p := FaceIntersects faces)
    (fun a b h ↦ (geometricFace_inter_nonempty_iff a b).mp h))
    f g hchain.to_reflTransGen
end Geometric
theorem IsVertexStarConnected.isDualConnected
    {faces : Finset (Finset Vertex)}
    (hstar : IsVertexStarConnected faces)
    (hinter : ∀ f g : Face faces,
      Relation.ReflTransGen (FaceIntersects faces) f g) :
    IsDualConnected faces := by
  intro f g
  exact (Relation.reflTransGen_closed
    (r := FaceIntersects faces) (p := FaceAdjacent faces)
    (fun a b hab ↦ by
      rcases hab with ⟨v, hv⟩
      exact hstar v a b (Finset.mem_inter.mp hv).1
        (Finset.mem_inter.mp hv).2)) f g (hinter f g)
def faceOfSubset {faces faces' : Finset (Finset Vertex)} (h : faces ⊆ faces') :
    Face faces → Face faces' :=
  fun f => ⟨f.1, h f.2⟩
omit [DecidableEq Vertex] in
@[simp]
theorem faceOfSubset_val {faces faces' : Finset (Finset Vertex)} (h : faces ⊆ faces')
    (f : Face faces) : (faceOfSubset h f).1 = f.1 :=
  rfl
omit [DecidableEq Vertex] in
theorem faceAdjacent_faceOfSubset {faces faces' : Finset (Finset Vertex)}
    (h : faces ⊆ faces') {f g : Face faces} (hfg : FaceAdjacent faces f g) :
    FaceAdjacent faces' (faceOfSubset h f) (faceOfSubset h g) := by
  rcases hfg with ⟨e, hecard, hef, heg⟩
  exact ⟨e, hecard, hef, heg⟩
omit [DecidableEq Vertex] in
theorem reflTransGen_faceAdjacent_faceOfSubset
    {faces faces' : Finset (Finset Vertex)} (h : faces ⊆ faces') {f g : Face faces}
    (hfg : Relation.ReflTransGen (FaceAdjacent faces) f g) :
    Relation.ReflTransGen (FaceAdjacent faces') (faceOfSubset h f) (faceOfSubset h g) := by
  induction hfg with
  | refl => exact Relation.ReflTransGen.refl
  | tail _hab hbc ih =>
      exact ih.tail (faceAdjacent_faceOfSubset h hbc)
theorem isDualConnected_union {left right : Finset (Finset Vertex)}
    (hleft : IsDualConnected left) (hright : IsDualConnected right)
    (fleft : Face left) (fright : Face right)
    (hcross : FaceAdjacent (left ∪ right)
      (faceOfSubset Finset.subset_union_left fleft)
      (faceOfSubset Finset.subset_union_right fright)) :
    IsDualConnected (left ∪ right) := by
  intro f g
  rcases Finset.mem_union.mp f.2 with hf | hf <;>
    rcases Finset.mem_union.mp g.2 with hg | hg
  · let f' : Face left := ⟨f.1, hf⟩
    let g' : Face left := ⟨g.1, hg⟩
    have hpath := reflTransGen_faceAdjacent_faceOfSubset (faces' := left ∪ right)
      Finset.subset_union_left (hleft f' g')
    simpa [f', g', faceOfSubset] using hpath
  · let f' : Face left := ⟨f.1, hf⟩
    let g' : Face right := ⟨g.1, hg⟩
    have hfirst := reflTransGen_faceAdjacent_faceOfSubset (faces' := left ∪ right)
      Finset.subset_union_left (hleft f' fleft)
    have hlast := reflTransGen_faceAdjacent_faceOfSubset (faces' := left ∪ right)
      Finset.subset_union_right (hright fright g')
    have hpath := (hfirst.tail hcross).trans hlast
    simpa [f', g', faceOfSubset] using hpath
  · let f' : Face right := ⟨f.1, hf⟩
    let g' : Face left := ⟨g.1, hg⟩
    have hfirst := reflTransGen_faceAdjacent_faceOfSubset (faces' := left ∪ right)
      Finset.subset_union_right (hright f' fright)
    have hlast := reflTransGen_faceAdjacent_faceOfSubset (faces' := left ∪ right)
      Finset.subset_union_left (hleft fleft g')
    have hpath := (hfirst.tail (faceAdjacent_symm hcross)).trans hlast
    simpa [f', g', faceOfSubset] using hpath
  · let f' : Face right := ⟨f.1, hf⟩
    let g' : Face right := ⟨g.1, hg⟩
    have hpath := reflTransGen_faceAdjacent_faceOfSubset (faces' := left ∪ right)
      Finset.subset_union_right (hright f' g')
    simpa [f', g', faceOfSubset] using hpath
def HasCrossEdge (left right : Finset (Finset Vertex)) : Prop :=
  ∃ (fleft : Face left) (fright : Face right),
      FaceAdjacent (left ∪ right)
        (faceOfSubset Finset.subset_union_left fleft)
        (faceOfSubset Finset.subset_union_right fright)
theorem isDualConnected_union_of_hasCrossEdge
    {left right : Finset (Finset Vertex)}
    (hleft : IsDualConnected left) (hright : IsDualConnected right)
    (hcross : HasCrossEdge left right) :
    IsDualConnected (left ∪ right) := by
  rcases hcross with ⟨fleft, fright, hcross⟩
  exact isDualConnected_union hleft hright fleft fright hcross
omit [DecidableEq Vertex] in
theorem isDualConnected_singleton (face : Finset Vertex) :
    IsDualConnected {face} := by
  intro f g
  have hfg : f = g := by
    apply Subtype.ext
    exact (Finset.mem_singleton.mp f.2).trans (Finset.mem_singleton.mp g.2).symm
  subst g
  exact Relation.ReflTransGen.refl
theorem isDualConnected_insert {faces : Finset (Finset Vertex)}
    (hfaces : IsDualConnected faces) (face : Finset Vertex) (anchor : Face faces)
    (hcross : FaceAdjacent (insert face faces)
      ⟨face, Finset.mem_insert_self face faces⟩
      (faceOfSubset (Finset.subset_insert face faces) anchor)) :
    IsDualConnected (insert face faces) := by
  apply isDualConnected_union_of_hasCrossEdge
    (isDualConnected_singleton face) hfaces
  refine ⟨⟨face, Finset.mem_singleton_self face⟩, anchor, ?_⟩
  simpa [faceOfSubset] using hcross
theorem IsStrongVertexStarConnected.isDualConnected
    {faces : Finset (Finset Vertex)}
    (hstar : IsStrongVertexStarConnected faces)
    (hinter : ∀ f g : Face faces,
      Relation.ReflTransGen (FaceIntersects faces) f g) :
    IsDualConnected faces :=
  hstar.isVertexStarConnected.isDualConnected hinter
structure SurfaceIncidence (faces : Finset (Finset Vertex)) : Prop where
  faces_nonempty : faces.Nonempty
  edge_valence_le_two :
    ∀ e ∈ edges faces, (faces.filter fun t => e ⊆ t).card ≤ 2
  dual_connected : IsDualConnected faces
end TriangleFamily
structure GeometricTriangulation (S : Type*) [TopologicalSpace S] where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  faces : Finset (Finset Vertex)
  faces_card : ∀ t ∈ faces, t.card = 3
  homeo : GeometricRealization Vertex faces ≃ₜ S
instance {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S) : Fintype T.Vertex := T.vertexFintype
instance {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S) : DecidableEq T.Vertex := T.vertexDecidableEq
theorem nonempty_geometricTriangulation_iff_explicit
    {S : Type*} [TopologicalSpace S] :
    Nonempty (GeometricTriangulation S) ↔
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (F : Finset (Finset V)),
        (∀ t ∈ F, t.card = 3) ∧ Nonempty (GeometricRealization V F ≃ₜ S) := by
  constructor
  · rintro ⟨T⟩
    exact ⟨T.Vertex, T.vertexFintype, T.vertexDecidableEq, T.faces,
      T.faces_card, ⟨T.homeo⟩⟩
  · rintro ⟨V, hVfinite, hVdecidable, F, hF, ⟨h⟩⟩
    letI : Fintype V := hVfinite
    letI : DecidableEq V := hVdecidable
    exact ⟨{ Vertex := V, faces := F, faces_card := hF, homeo := h }⟩
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
abbrev SurfaceIncidence : Prop :=
  TriangleFamily.SurfaceIncidence T.faces
abbrev realization : Set (T.Vertex → ℝ) :=
  GeometricRealization T.Vertex T.faces
include T in
theorem compactSpace : CompactSpace S :=
  Homeomorph.compactSpace T.homeo
include T in
theorem t2Space : T2Space S :=
  Topology.IsEmbedding.t2Space (Homeomorph.isEmbedding T.homeo.symm)
theorem faces_nonempty [Nonempty S] : T.faces.Nonempty := by
  let s : S := Classical.choice inferInstance
  rcases (T.homeo.symm s).2.2 with ⟨t, ht, _⟩
  exact ⟨t, ht⟩
theorem faces_isDualConnected_of_isVertexStarConnected [ConnectedSpace S]
    (hstar : TriangleFamily.IsVertexStarConnected T.faces) :
    TriangleFamily.IsDualConnected T.faces := by
  letI : ConnectedSpace T.realization :=
    T.homeo.connectedSpace_iff.mpr inferInstance
  have hpre : IsPreconnected (GeometricRealization T.Vertex T.faces) := by
    simpa only [Subtype.range_val] using
      (isPreconnected_range
        (continuous_subtype_val :
          Continuous (fun x : T.realization ↦ (x : T.Vertex → ℝ))))
  apply hstar.isDualConnected
  apply TriangleFamily.isFaceIntersectionConnected_of_isPreconnected _ hpre
  intro f
  rw [← Finset.card_pos, T.faces_card f.1 f.2]
  decide
theorem faces_isDualConnected_of_isStrongVertexStarConnected [ConnectedSpace S]
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces) :
    TriangleFamily.IsDualConnected T.faces :=
  T.faces_isDualConnected_of_isVertexStarConnected hstar.isVertexStarConnected
theorem three_le_card_vertex [Nonempty S] : 3 ≤ Fintype.card T.Vertex := by
  obtain ⟨t, ht⟩ := T.faces_nonempty
  calc
    3 = t.card := (T.faces_card t ht).symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ t)
    _ = Fintype.card T.Vertex := Finset.card_univ
def edges : Finset (Finset T.Vertex) :=
  T.faces.biUnion fun t => t.powersetCard 2
theorem card_of_mem_edges {e : Finset T.Vertex} (he : e ∈ T.edges) : e.card = 2 := by
  rcases Finset.mem_biUnion.mp he with ⟨t, _ht, het⟩
  exact (Finset.mem_powersetCard.mp het).2
theorem mem_edges_of_subset_face {e t : Finset T.Vertex} (ht : t ∈ T.faces) (het : e ⊆ t)
    (he : e.card = 2) : e ∈ T.edges :=
  Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_powersetCard.mpr ⟨het, he⟩⟩
abbrev Edge : Type :=
  {e : Finset T.Vertex // e ∈ T.edges}
abbrev Triangle : Type :=
  {t : Finset T.Vertex // t ∈ T.faces}
theorem edge_card (e : T.Edge) : e.1.card = 2 :=
  T.card_of_mem_edges e.2
theorem triangle_card (t : T.Triangle) : t.1.card = 3 :=
  T.faces_card t.1 t.2
noncomputable def edgeSource (e : T.Edge) : T.Vertex :=
  (Finset.card_eq_two.mp (T.edge_card e)).choose
noncomputable def edgeTarget (e : T.Edge) : T.Vertex :=
  (Finset.card_eq_two.mp (T.edge_card e)).choose_spec.choose
theorem edgeSource_ne_edgeTarget (e : T.Edge) : T.edgeSource e ≠ T.edgeTarget e :=
  (Finset.card_eq_two.mp (T.edge_card e)).choose_spec.choose_spec.1
theorem edge_eq_pair (e : T.Edge) : e.1 = {T.edgeSource e, T.edgeTarget e} :=
  (Finset.card_eq_two.mp (T.edge_card e)).choose_spec.choose_spec.2
theorem edgeSource_mem (e : T.Edge) : T.edgeSource e ∈ e.1 := by
  rw [T.edge_eq_pair e]
  simp
theorem edgeTarget_mem (e : T.Edge) : T.edgeTarget e ∈ e.1 := by
  rw [T.edge_eq_pair e]
  simp
def IsBoundaryEdge (e : T.Edge) : Prop :=
  (T.faces.filter fun t => e.1 ⊆ t).card = 1
end GeometricTriangulation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

section
/- PlaneComplex -/
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)
def IsTriangle (C : Set Plane) : Prop :=
  ∃ p : Fin 3 → Plane, AffineIndependent ℝ p ∧ C = convexHull ℝ (Set.range p)
theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
theorem affineIndependent_finset_coe {ι : Type*} {f : ι → Plane}
    (hf : AffineIndependent ℝ f) {S : Finset Plane} (hS : ∀ a ∈ S, a ∈ Set.range f) :
    AffineIndependent ℝ ((↑) : S → Plane) := by
  classical
  choose g hg using fun a : S => hS a.1 a.2
  have hinj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  have heq : ((↑) : S → Plane) = f ∘ g := by
    funext a
    exact (hg a).symm
  rw [heq]
  exact hf.comp_embedding ⟨g, hinj⟩
theorem affineIndependent_finset_of_card_le_two (A : Finset Plane) (hcard : A.card ≤ 2) :
    AffineIndependent ℝ ((↑) : A → Plane) := by
  interval_cases h : A.card
  · rw [Finset.card_eq_zero.mp h]
    exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    have hp : AffineIndependent ℝ ![a, b] := affineIndependent_of_ne (k := ℝ) hab
    apply affineIndependent_finset_coe hp
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
theorem segment_inter_segment_of_affineIndependent {x y z : Plane}
    (h : AffineIndependent ℝ ![x, y, z]) :
    segment ℝ x y ∩ segment ℝ y z = {y} := by
  classical
  have hxz : x ≠ z := h.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hS : AffineIndependent ℝ ((↑) : ({x, y, z} : Finset Plane) → Plane) := by
    refine affineIndependent_finset_coe h fun a ha => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hsub₁ : ({x, y} : Finset Plane) ⊆ {x, y, z} := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto
  have hsub₂ : ({y, z} : Finset Plane) ⊆ {x, y, z} := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto
  have hmain := hS.convexHull_inter hsub₁ hsub₂
  have hinter : ({x, y} ∩ {y, z} : Finset Plane) = {y} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h₁, rfl | rfl⟩
      · rfl
      · rcases h₁ with rfl | rfl
        · exact absurd rfl hxz
        · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  rw [← Finset.coe_inter, hinter] at hmain
  simpa [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, convexHull_singleton]
    using hmain.symm
theorem exists_mem_openSegment_inter_ball {a b : Plane} (hab : a ≠ b)
    {r : ℝ} (hr : 0 < r) :
    ∃ x : Plane, x ∈ openSegment ℝ a b ∧ x ∈ Metric.ball a r := by
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hab
  let t := min ((1 : ℝ) / 2) (r / (2 * d))
  have ht : 0 < t := by
    dsimp [t]
    exact lt_min (by norm_num) (div_pos hr (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let x := AffineMap.lineMap a b t
  refine ⟨x, ?_, ?_⟩
  · rw [openSegment_eq_image_lineMap]
    exact ⟨t, ⟨ht, ht1⟩, rfl⟩
  · rw [Metric.mem_ball, show dist x a = ‖t‖ * d by
      simp [x, d]]
    rw [Real.norm_eq_abs, abs_of_pos ht]
    have htle : t ≤ r / (2 * d) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right htle hd.le
    have hcalc : (r / (2 * d)) * d = r / 2 := by
      field_simp [hd.ne']
    rw [hcalc] at hmul
    linarith
theorem endpoint_not_mem_openSegment_of_mem_segment {a b x y : Plane}
    (hab : a ≠ b) (hxy : x ≠ y) (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) : a ∉ openSegment ℝ x y := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  intro ha
  rw [openSegment_eq_image_lineMap] at ha
  obtain ⟨u, hu, huEq⟩ := ha
  let c := (1 - u) * s + u * t
  have hmaps : AffineMap.lineMap (k := ℝ) a b 0 = AffineMap.lineMap (k := ℝ) a b c := by
    calc
      AffineMap.lineMap (k := ℝ) a b 0 = a := by simp
      _ = AffineMap.lineMap (k := ℝ) (AffineMap.lineMap (k := ℝ) a b s)
          (AffineMap.lineMap (k := ℝ) a b t) u := huEq.symm
      _ = AffineMap.lineMap (k := ℝ) a b c := by
        ext i
        simp [c, AffineMap.lineMap_apply_module]
        ring
  have hc : c = 0 := by
    exact (AffineMap.lineMap_injective ℝ hab hmaps).symm
  have hcoeff : 0 < 1 - u := sub_pos.mpr hu.2
  have htermS : 0 ≤ (1 - u) * s := mul_nonneg hcoeff.le hs.1
  have htermT : 0 ≤ u * t := mul_nonneg hu.1.le ht.1
  have htermS0 : (1 - u) * s = 0 := by
    dsimp [c] at hc
    nlinarith
  have htermT0 : u * t = 0 := by
    dsimp [c] at hc
    nlinarith
  have hs0 : s = 0 := (mul_eq_zero.mp htermS0).resolve_left hcoeff.ne'
  have ht0 : t = 0 := (mul_eq_zero.mp htermT0).resolve_left hu.1.ne'
  apply hxy
  rw [hs0, ht0]
theorem segment_subset_of_midpoint_mem_openSegment
    {P Q A B : Plane} (hPQ : P ≠ Q)
    (hAline : A ∈ affineSpan ℝ ({P, Q} : Set Plane))
    (hBline : B ∈ affineSpan ℝ ({P, Q} : Set Plane))
    (hmid : AffineMap.lineMap P Q (1 / 2 : ℝ) ∈ openSegment ℝ A B)
    (hAoutside : A ∉ openSegment ℝ P Q)
    (hBoutside : B ∉ openSegment ℝ P Q) :
    segment ℝ P Q ⊆ segment ℝ A B := by
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hAline
  obtain ⟨b, hb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hBline
  rw [openSegment_eq_image_lineMap] at hmid
  obtain ⟨u, hu, hum⟩ := hmid
  have hcompose :
      AffineMap.lineMap A B u =
        AffineMap.lineMap P Q ((1 - u) * a + u * b) := by
    rw [← ha, ← hb]
    ext k
    simp [AffineMap.lineMap_apply_module]
    ring
  have hparam : (1 - u) * a + u * b = 1 / 2 := by
    apply AffineMap.lineMap_injective ℝ hPQ
    rw [← hcompose]
    exact hum
  have haOutside : a ≤ 0 ∨ 1 ≤ a := by
    by_cases ha0 : a ≤ 0
    · exact Or.inl ha0
    · right
      apply le_of_not_gt
      intro ha1
      exact hAoutside (ha ▸ lineMap_mem_openSegment ℝ P Q ⟨lt_of_not_ge ha0, ha1⟩)
  have hbOutside : b ≤ 0 ∨ 1 ≤ b := by
    by_cases hb0 : b ≤ 0
    · exact Or.inl hb0
    · right
      apply le_of_not_gt
      intro hb1
      exact hBoutside (hb ▸ lineMap_mem_openSegment ℝ P Q ⟨lt_of_not_ge hb0, hb1⟩)
  have hbracket : (a ≤ 0 ∧ 1 ≤ b) ∨ (b ≤ 0 ∧ 1 ≤ a) := by
    rcases haOutside with ha0 | ha1 <;> rcases hbOutside with hb0 | hb1
    · have hleft : (1 - u) * a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) ha0
      have hright : u * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1.le hb0
      exfalso
      norm_num at hparam
      linarith
    · exact Or.inl ⟨ha0, hb1⟩
    · exact Or.inr ⟨hb0, ha1⟩
    · have hleft : 0 ≤ (1 - u) * (a - 1) :=
        mul_nonneg (by linarith [hu.2]) (sub_nonneg.mpr ha1)
      have hright : 0 ≤ u * (b - 1) :=
        mul_nonneg hu.1.le (sub_nonneg.mpr hb1)
      exfalso
      norm_num at hparam
      nlinarith
  have endpoints_mem (h : a ≤ 0 ∧ 1 ≤ b) :
      P ∈ segment ℝ A B ∧ Q ∈ segment ℝ A B := by
    have hab : a ≤ b := (h.1.trans (by norm_num : (0 : ℝ) ≤ 1)).trans h.2
    have hpScalar : Wbtw ℝ a 0 b :=
      (wbtw_iff_of_le hab).mpr ⟨h.1, (by norm_num : (0 : ℝ) ≤ 1).trans h.2⟩
    have hqScalar : Wbtw ℝ a 1 b :=
      (wbtw_iff_of_le hab).mpr ⟨h.1.trans (by norm_num), h.2⟩
    have hp := hpScalar.map (AffineMap.lineMap P Q)
    have hq := hqScalar.map (AffineMap.lineMap P Q)
    rw [ha, hb] at hp hq
    simpa using And.intro hp.mem_segment hq.mem_segment
  have endpoints_mem_rev (h : b ≤ 0 ∧ 1 ≤ a) :
      P ∈ segment ℝ B A ∧ Q ∈ segment ℝ B A := by
    have hba : b ≤ a := (h.1.trans (by norm_num : (0 : ℝ) ≤ 1)).trans h.2
    have hpScalar : Wbtw ℝ b 0 a :=
      (wbtw_iff_of_le hba).mpr ⟨h.1, (by norm_num : (0 : ℝ) ≤ 1).trans h.2⟩
    have hqScalar : Wbtw ℝ b 1 a :=
      (wbtw_iff_of_le hba).mpr ⟨h.1.trans (by norm_num), h.2⟩
    have hp := hpScalar.map (AffineMap.lineMap P Q)
    have hq := hqScalar.map (AffineMap.lineMap P Q)
    rw [ha, hb] at hp hq
    simpa using And.intro hp.mem_segment hq.mem_segment
  rcases hbracket with hab | hba
  · obtain ⟨hp, hq⟩ := endpoints_mem hab
    exact (convex_segment A B).segment_subset hp hq
  · obtain ⟨hp, hq⟩ := endpoints_mem_rev hba
    rw [segment_symm] at hp hq
    exact (convex_segment A B).segment_subset hp hq
theorem endpoint_secondCoords_eq_zero_of_two_axis_points {a b x y : Plane}
    (_ : a ≠ b) (hxy : x ≠ y) (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) (hx0 : x 1 = 0) (hy0 : y 1 = 0) :
    a 1 = 0 ∧ b 1 = 0 := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, hty⟩ := hy
  have hst : s ≠ t := by
    intro h
    apply hxy
    rw [← hsx, ← hty, h]
  have hsCoord := congrArg (fun p : Plane => p 1) hsx
  have htCoord := congrArg (fun p : Plane => p 1) hty
  simp only [Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hx0] at hsCoord
  simp only [Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hy0] at htCoord
  have hprod : (s - t) * (b 1 - a 1) = 0 := by
    nlinarith
  have hba : b 1 = a 1 := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hst))
  have ha : a 1 = 0 := by
    rw [hba] at hsCoord
    nlinarith
  exact ⟨ha, hba.trans ha⟩
structure PlaneComplex where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  position : Vertex → Plane
  position_injective : Function.Injective position
  simplexes : Finset (Finset Vertex)
  nonempty_of_mem : ∀ s ∈ simplexes, s.Nonempty
  card_le_three : ∀ s ∈ simplexes, s.card ≤ 3
  down_closed : ∀ s ∈ simplexes, ∀ s' ⊆ s, s'.Nonempty → s' ∈ simplexes
  affineIndependent : ∀ s ∈ simplexes, AffineIndependent ℝ fun v : s => position v
  face_inter : ∀ s ∈ simplexes, ∀ t ∈ simplexes,
    convexHull ℝ (position '' s) ∩ convexHull ℝ (position '' t) =
      convexHull ℝ (position '' ((s ∩ t : Finset Vertex) : Set Vertex))
structure TriangleMesh where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  position : Vertex → Plane
  position_injective : Function.Injective position
  triangles : Finset (Finset Vertex)
  card_triangle : ∀ t ∈ triangles, t.card = 3
  affineIndependent_triangle : ∀ t ∈ triangles,
    AffineIndependent ℝ fun v : t => position v
  triangle_inter : ∀ s ∈ triangles, ∀ t ∈ triangles,
    convexHull ℝ (position '' s) ∩ convexHull ℝ (position '' t) =
      convexHull ℝ (position '' ((s ∩ t : Finset Vertex) : Set Vertex))
instance (T : PlaneComplex) : Fintype T.Vertex := T.vertexFintype
instance (T : PlaneComplex) : DecidableEq T.Vertex := T.vertexDecidableEq
instance (T : TriangleMesh) : Fintype T.Vertex := T.vertexFintype
instance (T : TriangleMesh) : DecidableEq T.Vertex := T.vertexDecidableEq
namespace TriangleMesh
variable (M : TriangleMesh)
noncomputable def single (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) : TriangleMesh where
  Vertex := Fin 3
  position := p
  position_injective := hp.injective
  triangles := {Finset.univ}
  card_triangle := by simp
  affineIndependent_triangle := by
    intro t ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact hp.comp_embedding (Function.Embedding.subtype _)
  triangle_inter := by
    intro s hs t ht
    simp only [Finset.mem_singleton] at hs ht
    subst s
    subst t
    simp
noncomputable def mapAffineEquiv (e : Plane ≃ᵃ[ℝ] Plane) : TriangleMesh where
  Vertex := M.Vertex
  position := e ∘ M.position
  position_injective := e.injective.comp M.position_injective
  triangles := M.triangles
  card_triangle := M.card_triangle
  affineIndependent_triangle := by
    intro t ht
    exact (M.affineIndependent_triangle t ht).map' e.toAffineMap e.injective
  triangle_inter := by
    intro s hs t ht
    have hinter := M.triangle_inter s hs t ht
    simp only [Function.comp_apply, ← Set.image_image]
    change convexHull ℝ (e.toAffineMap '' (M.position '' (s : Set M.Vertex))) ∩
        convexHull ℝ (e.toAffineMap '' (M.position '' (t : Set M.Vertex))) =
      convexHull ℝ (e.toAffineMap '' (M.position '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    rw [← e.toAffineMap.image_convexHull, ← e.toAffineMap.image_convexHull,
      ← e.toAffineMap.image_convexHull]
    have hinj : Function.Injective e.toAffineMap := e.injective
    rw [← Set.image_inter hinj, hinter]
noncomputable def reposition (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex))) :
    TriangleMesh where
  Vertex := M.Vertex
  position := position'
  position_injective := hposition_injective
  triangles := M.triangles
  card_triangle := M.card_triangle
  affineIndependent_triangle := haffineIndependent
  triangle_inter := htriangle_inter
@[simp] theorem reposition_triangles (position' : M.Vertex → Plane)
    (hposition_injective : Function.Injective position')
    (haffineIndependent : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (htriangle_inter : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' s) ∩ convexHull ℝ (position' '' t) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex))) :
    (M.reposition position' hposition_injective haffineIndependent htriangle_inter).triangles =
      M.triangles := rfl
noncomputable def eraseTriangle (t : Finset M.Vertex) : TriangleMesh where
  Vertex := M.Vertex
  position := M.position
  position_injective := M.position_injective
  triangles := M.triangles.erase t
  card_triangle := by
    intro s hs
    exact M.card_triangle s (Finset.mem_of_mem_erase hs)
  affineIndependent_triangle := by
    intro s hs
    exact M.affineIndependent_triangle s (Finset.mem_of_mem_erase hs)
  triangle_inter := by
    intro s hs u hu
    exact M.triangle_inter s (Finset.mem_of_mem_erase hs) u (Finset.mem_of_mem_erase hu)
@[simp] theorem eraseTriangle_triangles (t : Finset M.Vertex) :
    (M.eraseTriangle t).triangles = M.triangles.erase t := rfl
theorem card_eraseTriangle_triangles {t : Finset M.Vertex} (ht : t ∈ M.triangles) :
    (M.eraseTriangle t).triangles.card + 1 = M.triangles.card := by
  change (M.triangles.erase t).card + 1 = M.triangles.card
  rw [Finset.card_erase_of_mem ht]
  have : 0 < M.triangles.card := Finset.card_pos.mpr ⟨t, ht⟩
  omega
noncomputable def reindex {V' : Type} [Fintype V'] [DecidableEq V']
    (position' : V' → Plane) (hposition_injective : Function.Injective position')
    (e : M.Vertex ↪ V')
    (hposition : ∀ v, position' (e v) = M.position v) : TriangleMesh where
  Vertex := V'
  position := position'
  position_injective := hposition_injective
  triangles := M.triangles.image fun t => t.map e
  card_triangle := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_map, M.card_triangle s hs]
  affineIndependent_triangle := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    let es : s ≃ s.map e := Equiv.ofBijective
      (fun v => ⟨e v, Finset.mem_map.mpr ⟨v, v.2, rfl⟩⟩)
      ⟨fun u v huv => Subtype.ext (e.injective (congrArg Subtype.val huv)), by
        rintro ⟨v', hv'⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
        exact ⟨⟨v, hv⟩, rfl⟩⟩
    apply (affineIndependent_equiv es).mp
    have h := M.affineIndependent_triangle s hs
    convert h using 1
    funext v
    exact hposition v
  triangle_inter := by
    intro s hs t ht
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
    have hinter := M.triangle_inter S hS T hT
    have himage (A : Finset M.Vertex) :
        position' '' ((A.map e : Finset V') : Set V') = M.position '' (A : Set M.Vertex) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
      constructor
      · rintro ⟨v', ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, (hposition v).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨e v, ⟨v, hv, rfl⟩, hposition v⟩
    rw [himage, himage]
    rw [← Finset.map_inter, himage]
    exact hinter
noncomputable def restrictTriangles (p : Finset M.Vertex → Prop) [DecidablePred p] :
    TriangleMesh where
  Vertex := M.Vertex
  position := M.position
  position_injective := M.position_injective
  triangles := M.triangles.filter p
  card_triangle := fun t ht => M.card_triangle t (Finset.mem_filter.mp ht).1
  affineIndependent_triangle := fun t ht =>
    M.affineIndependent_triangle t (Finset.mem_filter.mp ht).1
  triangle_inter := fun s hs t ht =>
    M.triangle_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
@[simp] theorem mem_restrictTriangles_triangles (p : Finset M.Vertex → Prop)
    [DecidablePred p] {t : Finset M.Vertex} :
    t ∈ (M.restrictTriangles p).triangles ↔ t ∈ M.triangles ∧ p t := by
  change t ∈ M.triangles.filter p ↔ t ∈ M.triangles ∧ p t
  rw [Finset.mem_filter]
theorem mapAffineEquiv_triangles (e : Plane ≃ᵃ[ℝ] Plane) :
    (M.mapAffineEquiv e).triangles = M.triangles := rfl
def faces : Finset (Finset M.Vertex) :=
  M.triangles.biUnion fun t => t.powerset.filter (·.Nonempty)
theorem mem_faces_iff {s : Finset M.Vertex} :
    s ∈ M.faces ↔ s.Nonempty ∧ ∃ t ∈ M.triangles, s ⊆ t := by
  simp only [faces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  aesop
noncomputable abbrev toPlaneComplex : PlaneComplex where
  Vertex := M.Vertex
  position := M.position
  position_injective := M.position_injective
  simplexes := M.faces
  nonempty_of_mem := fun _ hs => (M.mem_faces_iff.mp hs).1
  card_le_three := by
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact (Finset.card_le_card hst).trans (M.card_triangle t ht).le
  down_closed := by
    intro s hs s' hs's hs'ne
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact M.mem_faces_iff.mpr ⟨hs'ne, t, ht, hs's.trans hst⟩
  affineIndependent := by
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact (M.affineIndependent_triangle t ht).comp_embedding
      ⟨fun v : s => (⟨v.1, hst v.2⟩ : t), by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun q : t => q.1) h⟩
  face_inter := by
    intro s hs t ht
    obtain ⟨-, S, hS, hsS⟩ := M.mem_faces_iff.mp hs
    obtain ⟨-, T, hT, htT⟩ := M.mem_faces_iff.mp ht
    have hparent := M.triangle_inter S hS T hT
    have hposS : M.position '' (s : Set M.Vertex) ⊆ M.position '' (S : Set M.Vertex) :=
      Set.image_mono hsS
    have hposT : M.position '' (t : Set M.Vertex) ⊆ M.position '' (T : Set M.Vertex) :=
      Set.image_mono htT
    apply Set.Subset.antisymm
    · intro x hx
      have hxparent : x ∈ convexHull ℝ (M.position '' (S : Set M.Vertex)) ∩
          convexHull ℝ (M.position '' (T : Set M.Vertex)) :=
        ⟨convexHull_mono hposS hx.1, convexHull_mono hposT hx.2⟩
      rw [hparent] at hxparent
      have hSI : AffineIndependent ℝ
          ((↑) : (S.image M.position) → Plane) := by
        let e : S ≃ S.image M.position := Equiv.ofBijective
          (fun v => ⟨M.position v, Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩)
          ⟨fun a b hab => Subtype.ext (M.position_injective (congrArg Subtype.val hab)), by
            rintro ⟨p, hp⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨⟨v, hv⟩, rfl⟩⟩
        have heq : ((↑) : (S.image M.position) → Plane) ∘ e =
            (fun v : S => M.position v) := by rfl
        have hmono : AffineIndependent ℝ (((↑) : (S.image M.position) → Plane) ∘ e) := by
          rw [heq]
          exact M.affineIndependent_triangle S hS
        exact (affineIndependent_equiv e).mp hmono
      have hTI : AffineIndependent ℝ
          ((↑) : (T.image M.position) → Plane) := by
        let e : T ≃ T.image M.position := Equiv.ofBijective
          (fun v => ⟨M.position v, Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩)
          ⟨fun a b hab => Subtype.ext (M.position_injective (congrArg Subtype.val hab)), by
            rintro ⟨p, hp⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨⟨v, hv⟩, rfl⟩⟩
        have heq : ((↑) : (T.image M.position) → Plane) ∘ e =
            (fun v : T => M.position v) := by rfl
        have hmono : AffineIndependent ℝ (((↑) : (T.image M.position) → Plane) ∘ e) := by
          rw [heq]
          exact M.affineIndependent_triangle T hT
        exact (affineIndependent_equiv e).mp hmono
      have hsImage : s.image M.position ⊆ S.image M.position :=
        Finset.image_subset_image hsS
      have hSTImage : (S ∩ T).image M.position ⊆ S.image M.position :=
        Finset.image_subset_image Finset.inter_subset_left
      have hfirst := hSI.convexHull_inter hsImage hSTImage
      rw [← Finset.coe_inter] at hfirst
      have hxfirst : x ∈ convexHull ℝ ((s ∩ (S ∩ T)).image M.position : Set Plane) := by
        rw [Finset.image_inter _ _ M.position_injective, hfirst]
        constructor
        · simpa only [Finset.coe_image] using hx.1
        · simpa only [Finset.coe_image] using hxparent
      have hsST : s ∩ (S ∩ T) = s ∩ T := by
        ext v
        simp only [Finset.mem_inter]
        aesop
      rw [hsST] at hxfirst
      have hsTImage : (s ∩ T).image M.position ⊆ T.image M.position :=
        Finset.image_subset_image Finset.inter_subset_right
      have htImage : t.image M.position ⊆ T.image M.position :=
        Finset.image_subset_image htT
      have hsecond := hTI.convexHull_inter hsTImage htImage
      rw [← Finset.coe_inter] at hsecond
      have hxsecond : x ∈ convexHull ℝ (((s ∩ T) ∩ t).image M.position : Set Plane) := by
        rw [Finset.image_inter _ _ M.position_injective, hsecond]
        exact ⟨hxfirst, by simpa only [Finset.coe_image] using hx.2⟩
      have hinter : (s ∩ T) ∩ t = s ∩ t := by
        ext v
        simp only [Finset.mem_inter]
        aesop
      rw [hinter] at hxsecond
      simpa only [Finset.coe_image] using hxsecond
    · intro x hx
      exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
        convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩
end TriangleMesh
namespace PlaneComplex
variable (K : PlaneComplex)
def cellCarrier (s : Finset K.Vertex) : Set Plane :=
  convexHull ℝ (K.position '' s)
def support : Set Plane :=
  ⋃ s ∈ K.simplexes, K.cellCarrier s
theorem cellCarrier_subset_support {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    K.cellCarrier s ⊆ K.support :=
  Set.subset_biUnion_of_mem hs
theorem isCompact_cellCarrier (s : Finset K.Vertex) : IsCompact (K.cellCarrier s) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (s.finite_toSet.image K.position)
theorem isCompact_support : IsCompact K.support :=
  K.simplexes.finite_toSet.isCompact_biUnion fun s _ => K.isCompact_cellCarrier s
noncomputable def mapAffineEquiv (e : Plane ≃ᵃ[ℝ] Plane) : PlaneComplex where
  Vertex := K.Vertex
  position := e ∘ K.position
  position_injective := e.injective.comp K.position_injective
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    exact (K.affineIndependent s hs).map' e.toAffineMap e.injective
  face_inter := by
    intro s hs t ht
    have hinter := K.face_inter s hs t ht
    simp only [Function.comp_apply, ← Set.image_image]
    change convexHull ℝ (e.toAffineMap '' (K.position '' (s : Set K.Vertex))) ∩
        convexHull ℝ (e.toAffineMap '' (K.position '' (t : Set K.Vertex))) =
      convexHull ℝ
        (e.toAffineMap '' (K.position '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    rw [← e.toAffineMap.image_convexHull, ← e.toAffineMap.image_convexHull,
      ← e.toAffineMap.image_convexHull]
    rw [← Set.image_inter (f := e.toAffineMap) e.injective, hinter]
@[simp] theorem mapAffineEquiv_simplexes (e : Plane ≃ᵃ[ℝ] Plane) :
    (K.mapAffineEquiv e).simplexes = K.simplexes := rfl
theorem mapAffineEquiv_cellCarrier (e : Plane ≃ᵃ[ℝ] Plane)
    (s : Finset K.Vertex) :
    (K.mapAffineEquiv e).cellCarrier s = e '' K.cellCarrier s := by
  change convexHull ℝ ((e ∘ K.position) '' (s : Set K.Vertex)) =
    e '' convexHull ℝ (K.position '' (s : Set K.Vertex))
  rw [Set.image_comp]
  exact (e.toAffineMap.image_convexHull _).symm
theorem mapAffineEquiv_support (e : Plane ≃ᵃ[ℝ] Plane) :
    (K.mapAffineEquiv e).support = e '' K.support := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hmem, hx⟩ := Set.mem_iUnion.mp hs
    obtain ⟨y, hy, rfl⟩ := (K.mapAffineEquiv_cellCarrier e s) ▸ hx
    exact ⟨y, K.cellCarrier_subset_support hmem hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hmem, hy⟩ := Set.mem_iUnion.mp hs
    apply (K.mapAffineEquiv e).cellCarrier_subset_support (s := s) hmem
    exact (K.mapAffineEquiv_cellCarrier e s).symm ▸ Set.mem_image_of_mem e hy
def cells : Finset (Finset K.Vertex) :=
  K.simplexes.filter fun s => s.card = 3
def edges : Finset (Finset K.Vertex) :=
  K.simplexes.filter fun s => s.card = 2
noncomputable abbrev oneSkeleton : PlaneComplex where
  Vertex := K.Vertex
  position := K.position
  position_injective := K.position_injective
  simplexes := K.simplexes.filter fun s => s.card ≤ 2
  nonempty_of_mem := by
    intro s hs
    exact K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
  card_le_three := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2.trans (by omega)
  down_closed := by
    intro s hs t hts ht
    apply Finset.mem_filter.mpr
    exact ⟨K.down_closed s (Finset.mem_filter.mp hs).1 t hts ht,
      (Finset.card_le_card hts).trans (Finset.mem_filter.mp hs).2⟩
  affineIndependent := by
    intro s hs
    exact K.affineIndependent s (Finset.mem_filter.mp hs).1
  face_inter := by
    intro s hs t ht
    exact K.face_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
@[simp] theorem mem_oneSkeleton_simplexes {s : Finset K.Vertex} :
    s ∈ K.oneSkeleton.simplexes ↔ s ∈ K.simplexes ∧ s.card ≤ 2 := by
  classical
  exact Finset.mem_filter
@[simp] theorem oneSkeleton_position : K.oneSkeleton.position = K.position := rfl
@[simp] theorem oneSkeleton_cellCarrier (s : Finset K.Vertex) :
    K.oneSkeleton.cellCarrier s = K.cellCarrier s := rfl
theorem oneSkeleton_support_subset : K.oneSkeleton.support ⊆ K.support := by
  intro x hx
  rw [PlaneComplex.support] at hx ⊢
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨hsK, -⟩ := K.mem_oneSkeleton_simplexes.mp hs
  exact ⟨s, hsK, hxs⟩
theorem oneSkeleton_support_eq (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2) :
    K.oneSkeleton.support = K.support := by
  apply Set.Subset.antisymm K.oneSkeleton_support_subset
  intro x hx
  rw [PlaneComplex.support] at hx ⊢
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨s, hs, hxs⟩ := hx
  exact ⟨s, K.mem_oneSkeleton_simplexes.mpr ⟨hs, hgraph s hs⟩, hxs⟩
theorem oneSkeleton_isGraph :
    ∀ s ∈ K.oneSkeleton.simplexes, s.card ≤ 2 := by
  intro s hs
  exact (K.mem_oneSkeleton_simplexes.mp hs).2
noncomputable def subordinateTo (L K : PlaneComplex) : PlaneComplex := by
  classical
  exact {
    Vertex := L.Vertex
    position := L.position
    position_injective := L.position_injective
    simplexes := L.simplexes.filter fun s =>
      ∃ t ∈ K.simplexes, L.cellCarrier s ⊆ K.cellCarrier t
    nonempty_of_mem := by
      intro s hs
      exact L.nonempty_of_mem s (Finset.mem_filter.mp hs).1
    card_le_three := by
      intro s hs
      exact L.card_le_three s (Finset.mem_filter.mp hs).1
    down_closed := by
      intro s hs u hus hu
      obtain ⟨hsL, t, htK, hst⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      refine ⟨L.down_closed s hsL u hus hu, t, htK, ?_⟩
      exact (convexHull_mono (Set.image_mono hus)).trans hst
    affineIndependent := by
      intro s hs
      exact L.affineIndependent s (Finset.mem_filter.mp hs).1
    face_inter := by
      intro s hs t ht
      exact L.face_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }
theorem mem_subordinateTo_simplexes_iff (L K : PlaneComplex) {s : Finset L.Vertex} :
    s ∈ (L.subordinateTo K).simplexes ↔
      s ∈ L.simplexes ∧ ∃ t ∈ K.simplexes, L.cellCarrier s ⊆ K.cellCarrier t := by
  classical
  exact Finset.mem_filter
@[simp] theorem subordinateTo_position (L K : PlaneComplex) :
    (L.subordinateTo K).position = L.position := rfl
@[simp] theorem subordinateTo_cellCarrier (L K : PlaneComplex) (s : Finset L.Vertex) :
    (L.subordinateTo K).cellCarrier s = L.cellCarrier s := rfl
theorem subordinateTo_support_subset (L K : PlaneComplex) :
    (L.subordinateTo K).support ⊆ K.support := by
  intro x hx
  rw [PlaneComplex.support] at hx ⊢
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨-, t, ht, hst⟩ := (L.mem_subordinateTo_simplexes_iff K).mp hs
  exact ⟨t, ht, hst hxs⟩
noncomputable def restrictToSet (K : PlaneComplex) (A : Set Plane) : PlaneComplex := by
  classical
  exact {
    Vertex := K.Vertex
    position := K.position
    position_injective := K.position_injective
    simplexes := K.simplexes.filter fun s => K.cellCarrier s ⊆ A
    nonempty_of_mem := fun s hs => K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
    card_le_three := fun s hs => K.card_le_three s (Finset.mem_filter.mp hs).1
    down_closed := by
      intro s hs t hts ht
      obtain ⟨hsK, hsA⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      exact ⟨K.down_closed s hsK t hts ht,
        (convexHull_mono (Set.image_mono hts)).trans hsA⟩
    affineIndependent := fun s hs => K.affineIndependent s (Finset.mem_filter.mp hs).1
    face_inter := fun s hs t ht =>
      K.face_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }
@[simp] theorem mem_restrictToSet_simplexes_iff (K : PlaneComplex) (A : Set Plane)
    {s : Finset K.Vertex} :
    s ∈ (K.restrictToSet A).simplexes ↔ s ∈ K.simplexes ∧ K.cellCarrier s ⊆ A := by
  classical
  exact Finset.mem_filter
@[simp] theorem restrictToSet_cellCarrier (K : PlaneComplex) (A : Set Plane)
    (s : Finset K.Vertex) :
    (K.restrictToSet A).cellCarrier s = K.cellCarrier s := rfl
theorem restrictToSet_support_subset (K : PlaneComplex) (A : Set Plane) :
    (K.restrictToSet A).support ⊆ A := by
  intro x hx
  rw [PlaneComplex.support] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  exact (K.mem_restrictToSet_simplexes_iff A).mp hs |>.2 hxs
def IsPure2 : Prop :=
  ∀ s ∈ K.simplexes, ∃ t ∈ K.simplexes, s ⊆ t ∧ t.card = 3
end PlaneComplex
namespace TriangleMesh
variable (M : TriangleMesh)
theorem toPlaneComplex_support :
    M.toPlaneComplex.support = ⋃ t ∈ M.triangles,
      convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
  ext x
  rw [PlaneComplex.support]
  simp only [toPlaneComplex, PlaneComplex.cellCarrier, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
    exact ⟨t, ht, convexHull_mono (Set.image_mono hst) hxs⟩
  · rintro ⟨t, ht, hxt⟩
    refine ⟨t, ?_, hxt⟩
    exact M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by rw [M.card_triangle t ht]; omega),
      t, ht, subset_rfl⟩
theorem eraseTriangle_support_subset (t : Finset M.Vertex) :
    (M.eraseTriangle t).toPlaneComplex.support ⊆ M.toPlaneComplex.support := by
  rw [TriangleMesh.toPlaneComplex_support, TriangleMesh.toPlaneComplex_support]
  intro p hp
  simp only [eraseTriangle_triangles, Set.mem_iUnion] at hp ⊢
  obtain ⟨s, hs, hps⟩ := hp
  obtain ⟨_, hsM⟩ := Finset.mem_erase.mp hs
  exact ⟨s, hsM, hps⟩
theorem support_eq_eraseTriangle_union_triangleCarrier {t : Finset M.Vertex}
    (ht : t ∈ M.triangles) :
    M.toPlaneComplex.support =
      (M.eraseTriangle t).toPlaneComplex.support ∪
        convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
  rw [TriangleMesh.toPlaneComplex_support, TriangleMesh.toPlaneComplex_support]
  ext p
  simp only [eraseTriangle_triangles, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨s, hs, hps⟩
    by_cases hst : s = t
    · exact Or.inr (hst ▸ hps)
    · exact Or.inl ⟨s, Finset.mem_erase.mpr ⟨hst, hs⟩, hps⟩
  · rintro (⟨s, hs, hps⟩ | hpt)
    · exact ⟨s, (Finset.mem_erase.mp hs).2, hps⟩
    · exact ⟨t, ht, hpt⟩
theorem single_support (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) :
    (single p hp).toPlaneComplex.support = convexHull ℝ (Set.range p) := by
  rw [toPlaneComplex_support]
  ext x
  simp only [Set.mem_iUnion]
  unfold single
  constructor
  · rintro ⟨t, ht, hxt⟩
    change t ∈ ({Finset.univ} : Finset (Finset (Fin 3))) at ht
    have ht' : t = Finset.univ := Finset.mem_singleton.mp ht
    subst t
    change x ∈ convexHull ℝ
      (p '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))) at hxt
    simpa using hxt
  · intro hx
    refine ⟨Finset.univ, ?_, ?_⟩
    · change (Finset.univ : Finset (Fin 3)) ∈
        ({Finset.univ} : Finset (Finset (Fin 3)))
      exact Finset.mem_singleton_self _
    · change x ∈ convexHull ℝ
        (p '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)))
      simpa using hx
theorem toPlaneComplex_isPure2 : M.toPlaneComplex.IsPure2 := by
  intro s hs
  obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
  exact ⟨t, M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by rw [M.card_triangle t ht]; omega),
      t, ht, subset_rfl⟩, hst, M.card_triangle t ht⟩
theorem toPlaneComplex_cells : M.toPlaneComplex.cells = M.triangles := by
  ext s
  constructor
  · intro hs
    rcases Finset.mem_filter.mp hs with ⟨hsFace, hsCard⟩
    obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hsFace
    have hstEq : s = t := by
      apply Finset.eq_of_subset_of_card_le hst
      change t.card ≤ s.card
      rw [M.card_triangle t ht, hsCard]
    rwa [hstEq]
  · intro hs
    apply Finset.mem_filter.mpr
    exact ⟨M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by
      rw [M.card_triangle s hs]
      omega), s, hs, subset_rfl⟩, M.card_triangle s hs⟩
theorem mapAffineEquiv_support (e : Plane ≃ᵃ[ℝ] Plane) :
    (M.mapAffineEquiv e).toPlaneComplex.support = e '' M.toPlaneComplex.support := by
  rw [toPlaneComplex_support, toPlaneComplex_support]
  change (⋃ t ∈ M.triangles,
      convexHull ℝ ((fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex))) =
    e '' (⋃ t ∈ M.triangles, convexHull ℝ (M.position '' (t : Set M.Vertex)))
  have hcarrier (t : Finset M.Vertex) :
      convexHull ℝ ((fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex)) =
        e '' convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
    have himage : (fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex) =
        e '' (M.position '' (t : Set M.Vertex)) := by
      exact (Set.image_image e M.position (t : Set M.Vertex)).symm
    rw [himage]
    change convexHull ℝ (e.toAffineMap '' (M.position '' (t : Set M.Vertex))) =
      e.toAffineMap '' convexHull ℝ (M.position '' (t : Set M.Vertex))
    exact (e.toAffineMap.image_convexHull _).symm
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨t, ht, hxt⟩
    rw [hcarrier] at hxt
    obtain ⟨y, hyt, rfl⟩ := hxt
    exact ⟨y, ⟨t, ht, hyt⟩, rfl⟩
  · rintro ⟨y, ⟨t, ht, hyt⟩, rfl⟩
    exact ⟨t, ht, by rw [hcarrier]; exact ⟨y, hyt, rfl⟩⟩
theorem reindex_support {V' : Type} [Fintype V'] [DecidableEq V']
    (position' : V' → Plane) (hposition_injective : Function.Injective position')
    (e : M.Vertex ↪ V') (hposition : ∀ v, position' (e v) = M.position v) :
    (M.reindex position' hposition_injective e hposition).toPlaneComplex.support =
      M.toPlaneComplex.support := by
  rw [toPlaneComplex_support, toPlaneComplex_support]
  change (⋃ t ∈ M.triangles.image fun s => s.map e,
      convexHull ℝ (position' '' (t : Set V'))) =
    ⋃ s ∈ M.triangles, convexHull ℝ (M.position '' (s : Set M.Vertex))
  have himage (s : Finset M.Vertex) :
      position' '' ((s.map e : Finset V') : Set V') = M.position '' (s : Set M.Vertex) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro ⟨v', ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (hposition v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e v, ⟨v, hv, rfl⟩, hposition v⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨s, hs, by rw [← himage]; exact hxt⟩
  · rintro ⟨s, hs, hxs⟩
    exact ⟨s.map e, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      by rw [himage]; exact hxs⟩
end TriangleMesh
namespace PlaneComplex
variable (K : PlaneComplex)
def Subdivides (K' K : PlaneComplex) : Prop :=
  K'.support = K.support ∧
    ∀ s' ∈ K'.simplexes, ∃ s ∈ K.simplexes, K'.cellCarrier s' ⊆ K.cellCarrier s
theorem Subdivides.refl (K : PlaneComplex) : K.Subdivides K :=
  ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩⟩
theorem Subdivides.trans {K₂ K₁ K₀ : PlaneComplex}
    (h₂₁ : K₂.Subdivides K₁) (h₁₀ : K₁.Subdivides K₀) :
    K₂.Subdivides K₀ := by
  constructor
  · exact h₂₁.1.trans h₁₀.1
  · intro s hs
    obtain ⟨t, ht, hst⟩ := h₂₁.2 s hs
    obtain ⟨u, hu, htu⟩ := h₁₀.2 t ht
    exact ⟨u, hu, hst.trans htu⟩
theorem Subdivides.mapAffineEquiv {K' K : PlaneComplex} (h : K'.Subdivides K)
    (e : Plane ≃ᵃ[ℝ] Plane) :
    (K'.mapAffineEquiv e).Subdivides (K.mapAffineEquiv e) := by
  constructor
  · rw [K'.mapAffineEquiv_support, K.mapAffineEquiv_support, h.1]
  · intro s hs
    change s ∈ K'.simplexes at hs
    obtain ⟨t, ht, hst⟩ := h.2 s hs
    refine ⟨t, ht, ?_⟩
    exact (K'.mapAffineEquiv_cellCarrier e s).symm ▸ (K.mapAffineEquiv_cellCarrier e t).symm ▸ Set.image_mono hst
theorem subordinateTo_subdivides (L K : PlaneComplex)
    (hsupport : (L.subordinateTo K).support = K.support) :
    (L.subordinateTo K).Subdivides K := by
  refine ⟨hsupport, ?_⟩
  intro s hs
  obtain ⟨-, t, ht, hst⟩ := (L.mem_subordinateTo_simplexes_iff K).mp hs
  exact ⟨t, ht, hst⟩
end PlaneComplex
def IsAffineOn (f : Plane → Plane) (A : Set Plane) : Prop :=
  ∃ g : Plane →ᵃ[ℝ] Plane, Set.EqOn f g A
def IsPLOn (K : PlaneComplex) (f : Plane → Plane) : Prop :=
  ∃ K' : PlaneComplex, K'.Subdivides K ∧
    ∀ s' ∈ K'.simplexes, IsAffineOn f (K'.cellCarrier s')
def IsPLEmbeddingOn (K : PlaneComplex) (f : Plane → Plane) : Prop :=
  IsPLOn K f ∧ Set.InjOn f K.support
def IsPLOnSet (A : Set Plane) (f : Plane → Plane) : Prop :=
  ∃ K : PlaneComplex, K.support = A ∧ IsPLOn K f
namespace IsAffineOn
theorem mono {f : Plane → Plane} {A B : Set Plane} (hf : IsAffineOn f A) (hBA : B ⊆ A) :
    IsAffineOn f B := by
  obtain ⟨g, hfg⟩ := hf
  exact ⟨g, hfg.mono hBA⟩
theorem comp {f g : Plane → Plane} {A B : Set Plane}
    (hg : IsAffineOn g B) (hf : IsAffineOn f A) (hmap : Set.MapsTo f A B) :
    IsAffineOn (g ∘ f) A := by
  obtain ⟨F, hfF⟩ := hf
  obtain ⟨G, hgG⟩ := hg
  refine ⟨G.comp F, fun x hx => ?_⟩
  change g (f x) = G (F x)
  rw [hfF hx, hgG (by rw [← hfF hx]; exact hmap hx)]
theorem continuousOn {f : Plane → Plane} {A : Set Plane} (hf : IsAffineOn f A) :
    ContinuousOn f A := by
  obtain ⟨g, hfg⟩ := hf
  exact g.continuous_of_finiteDimensional.continuousOn.congr fun x hx => hfg hx
theorem image_segment {f : Plane → Plane} {A : Set Plane} (hf : IsAffineOn f A)
    {x y : Plane} (hsegment : segment ℝ x y ⊆ A) :
    f '' segment ℝ x y = segment ℝ (f x) (f y) := by
  obtain ⟨g, hfg⟩ := hf
  calc
    f '' segment ℝ x y = g '' segment ℝ x y :=
      Set.image_congr fun z hz => hfg (hsegment hz)
    _ = segment ℝ (g x) (g y) := _root_.image_segment ℝ g x y
    _ = segment ℝ (f x) (f y) := by
      rw [hfg (hsegment (left_mem_segment ℝ x y)),
        hfg (hsegment (right_mem_segment ℝ x y))]
theorem image_convexHull {f : Plane → Plane} {A : Set Plane}
    (hf : IsAffineOn f (convexHull ℝ A)) :
    convexHull ℝ (f '' A) = f '' convexHull ℝ A := by
  obtain ⟨g, hfg⟩ := hf
  have himageA : f '' A = g '' A := Set.image_congr fun x hx =>
    hfg (subset_convexHull ℝ A hx)
  rw [himageA, ← g.image_convexHull]
  exact Set.image_congr fun x hx => (hfg hx).symm
end IsAffineOn
namespace IsPLOn
theorem of_affineOn_support {K : PlaneComplex} {f : Plane → Plane}
    (hf : IsAffineOn f K.support) : IsPLOn K f := by
  refine ⟨K, PlaneComplex.Subdivides.refl K, ?_⟩
  intro s hs
  obtain ⟨g, hfg⟩ := hf
  exact ⟨g, hfg.mono (K.cellCarrier_subset_support hs)⟩
theorem of_subdivision {K' K : PlaneComplex} {f : Plane → Plane}
    (hsubdivision : K'.Subdivides K) (hf : IsPLOn K' f) : IsPLOn K f := by
  obtain ⟨L, hL, haffine⟩ := hf
  exact ⟨L, hL.trans hsubdivision, haffine⟩
theorem continuousOn {K : PlaneComplex} {f : Plane → Plane} (hf : IsPLOn K f) :
    ContinuousOn f K.support := by
  obtain ⟨K', hsubdivision, haffine⟩ := hf
  rw [← hsubdivision.1]
  let carriers : K'.simplexes → Set Plane := fun s => K'.cellCarrier s.1
  have hlocal : LocallyFinite carriers := locallyFinite_of_finite carriers
  have hclosed : ∀ s, IsClosed (carriers s) := fun s =>
    (K'.isCompact_cellCarrier s.1).isClosed
  have hcontinuous : ∀ s, ContinuousOn f (carriers s) := fun s =>
    (haffine s.1 s.2).continuousOn
  have hglued := hlocal.continuousOn_iUnion hclosed hcontinuous
  simpa only [PlaneComplex.support, carriers, Set.iUnion_subtype] using hglued
theorem affineConjugate {K : PlaneComplex} {f : Plane → Plane} (hf : IsPLOn K f)
    (source target : Plane ≃ᵃ[ℝ] Plane) :
    IsPLOn (K.mapAffineEquiv source) (fun x => target (f (source.symm x))) := by
  obtain ⟨K', hsubdivision, haffine⟩ := hf
  refine ⟨K'.mapAffineEquiv source, hsubdivision.mapAffineEquiv source, ?_⟩
  intro s hs
  change s ∈ K'.simplexes at hs
  obtain ⟨g, hfg⟩ := haffine s hs
  refine ⟨target.toAffineMap.comp (g.comp source.symm.toAffineMap), ?_⟩
  intro x hx
  have hx' : x ∈ source '' K'.cellCarrier s := (K'.mapAffineEquiv_cellCarrier source s) ▸ hx
  obtain ⟨y, hy, rfl⟩ := hx'
  change target (f (source.symm (source y))) =
    target (g (source.symm (source y)))
  rw [source.symm_apply_apply]
  exact congrArg target (hfg hy)
end IsPLOn
namespace PlaneComplex
variable (K : PlaneComplex)
theorem mem_simplexes_of_mem_cells {t : Finset K.Vertex} (ht : t ∈ K.cells) :
    t ∈ K.simplexes :=
  (Finset.mem_filter.mp ht).1
theorem card_of_mem_cells {t : Finset K.Vertex} (ht : t ∈ K.cells) : t.card = 3 :=
  (Finset.mem_filter.mp ht).2
noncomputable def baryEval (x : K.Vertex → ℝ) : Plane :=
  ∑ v, x v • K.position v
theorem continuous_baryEval :
    Continuous fun x : K.Vertex → ℝ => K.baryEval x := by
  unfold baryEval
  exact continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const
theorem baryEval_eq_sum_of_support {x : K.Vertex → ℝ} {t : Finset K.Vertex}
    (hsupp : ∀ v ∉ t, x v = 0) :
    K.baryEval x = ∑ v ∈ t, x v • K.position v :=
  (Finset.sum_subset (Finset.subset_univ t)
    (fun v _ hv => by rw [hsupp v hv, zero_smul])).symm
theorem sum_eq_sum_of_support {x : K.Vertex → ℝ} {t : Finset K.Vertex}
    (hsupp : ∀ v ∉ t, x v = 0) :
    ∑ v, x v = ∑ v ∈ t, x v :=
  (Finset.sum_subset (Finset.subset_univ t) (fun v _ hv => hsupp v hv)).symm
theorem baryEval_mem_cellCarrier {x : K.Vertex → ℝ} {t : Finset K.Vertex}
    (hsupp : ∀ v ∉ t, x v = 0) (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1) :
    K.baryEval x ∈ K.cellCarrier t := by
  have hsum_t : ∑ v ∈ t, x v = 1 := by
    rw [← K.sum_eq_sum_of_support hsupp]
    exact h1
  rw [K.baryEval_eq_sum_of_support hsupp, cellCarrier,
    ← Finset.centerMass_eq_of_sum_1 _ _ hsum_t]
  exact Finset.centerMass_mem_convexHull t (fun v _ => h0 v) (by rw [hsum_t]; norm_num)
    (fun v hv => Set.mem_image_of_mem _ hv)
theorem exists_weights_of_mem_cellCarrier {p : Plane} {t : Finset K.Vertex}
    (hp : p ∈ K.cellCarrier t) :
    ∃ x : K.Vertex → ℝ, (∀ v ∉ t, x v = 0) ∧ (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
      K.baryEval x = p := by
  classical
  rw [cellCarrier, ← Finset.coe_image, Finset.convexHull_eq] at hp
  obtain ⟨w, hw0, hw1, hwp⟩ := hp
  have himg : ∀ g : Plane → ℝ, ∑ q ∈ t.image K.position, g q = ∑ v ∈ t, g (K.position v) :=
    fun g => Finset.sum_image fun v _ v' _ h => K.position_injective h
  refine ⟨fun v => if v ∈ t then w (K.position v) else 0, fun v hv => by simp [hv], ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ t
    · simpa [hv] using hw0 _ (Finset.mem_image_of_mem _ hv)
    · simp [hv]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← himg]
    exact hw1
  · have hsupp : ∀ v ∉ t, (fun v => if v ∈ t then w (K.position v) else 0) v = 0 :=
      fun v hv => by simp [hv]
    rw [K.baryEval_eq_sum_of_support hsupp]
    have hite : ∑ v ∈ t, (if v ∈ t then w (K.position v) else 0) • K.position v =
        ∑ v ∈ t, w (K.position v) • K.position v :=
      Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    have himg2 : ∑ q ∈ t.image K.position, w q • q =
        ∑ v ∈ t, w (K.position v) • K.position v :=
      Finset.sum_image fun v _ v' _ h => K.position_injective h
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hwp
    simp only [id_eq] at hwp
    rw [hite, ← himg2]
    exact hwp
theorem baryEval_injOn_face {t : Finset K.Vertex} (ht : t ∈ K.simplexes)
    {x y : K.Vertex → ℝ}
    (hx : ∀ v ∉ t, x v = 0) (hy : ∀ v ∉ t, y v = 0)
    (hx1 : ∑ v, x v = 1) (hy1 : ∑ v, y v = 1)
    (heq : K.baryEval x = K.baryEval y) : x = y := by
  classical
  have hAI := K.affineIndependent t ht
  have hx1' : ∑ v : ↥t, x v.1 = 1 := by
    rw [Finset.sum_coe_sort t (fun v => x v), ← K.sum_eq_sum_of_support hx]
    exact hx1
  have hy1' : ∑ v : ↥t, y v.1 = 1 := by
    rw [Finset.sum_coe_sort t (fun v => y v), ← K.sum_eq_sum_of_support hy]
    exact hy1
  have hxcomb : Finset.univ.affineCombination ℝ (fun v : ↥t => K.position v)
      (fun v : ↥t => x v.1) = K.baryEval x := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hx1',
      K.baryEval_eq_sum_of_support hx, ← Finset.sum_coe_sort t (fun v => x v • K.position v)]
  have hycomb : Finset.univ.affineCombination ℝ (fun v : ↥t => K.position v)
      (fun v : ↥t => y v.1) = K.baryEval y := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hy1',
      K.baryEval_eq_sum_of_support hy, ← Finset.sum_coe_sort t (fun v => y v • K.position v)]
  have hind := hAI.indicator_eq_of_affineCombination_eq Finset.univ Finset.univ _ _ hx1' hy1'
    (by rw [hxcomb, hycomb, heq])
  funext v
  by_cases hv : v ∈ t
  · have := congrFun hind ⟨v, hv⟩
    simpa using this
  · rw [hx v hv, hy v hv]
end PlaneComplex
noncomputable def PlaneComplex.realizationHomeomorph (K : PlaneComplex) (hpure : K.IsPure2) :
    GeometricRealization K.Vertex K.cells ≃ₜ K.support := by
  classical
  have hmem : ∀ x : GeometricRealization K.Vertex K.cells, K.baryEval x.1 ∈ K.support := by
    rintro ⟨x, ⟨h0, h1⟩, t, ht, hsupp⟩
    exact Set.mem_biUnion (K.mem_simplexes_of_mem_cells ht)
      (K.baryEval_mem_cellCarrier hsupp h0 h1)
  let φ : GeometricRealization K.Vertex K.cells → K.support :=
    fun x => ⟨K.baryEval x.1, hmem x⟩
  have hcont : Continuous φ :=
    Continuous.subtype_mk (K.continuous_baryEval.comp continuous_subtype_val) _
  have hinj : Function.Injective φ := by
    rintro ⟨x, ⟨hx0, hx1⟩, t, ht, hxsupp⟩ ⟨y, ⟨hy0, hy1⟩, u, hu, hysupp⟩ heqφ
    have heval : K.baryEval x = K.baryEval y := congrArg Subtype.val heqφ
    have hpx := K.baryEval_mem_cellCarrier hxsupp hx0 hx1
    have hpy := K.baryEval_mem_cellCarrier hysupp hy0 hy1
    have hpint : K.baryEval x ∈ K.cellCarrier (t ∩ u) := by
      have hfi := K.face_inter t (K.mem_simplexes_of_mem_cells ht) u
        (K.mem_simplexes_of_mem_cells hu)
      have : K.baryEval x ∈
          convexHull ℝ (K.position '' t) ∩ convexHull ℝ (K.position '' u) :=
        ⟨hpx, by rw [heval]; exact hpy⟩
      rw [hfi] at this
      exact this
    obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hpint
    have hzt : ∀ v ∉ t, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_left hmem)
    have hzu : ∀ v ∉ u, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_right hmem)
    have hxz : x = z := K.baryEval_injOn_face (K.mem_simplexes_of_mem_cells ht)
      hxsupp hzt hx1 hz1 (by rw [hzeval])
    have hyz : y = z := K.baryEval_injOn_face (K.mem_simplexes_of_mem_cells hu)
      hysupp hzu hy1 hz1 (by rw [hzeval, ← heval])
    exact Subtype.ext (hxz.trans hyz.symm)
  have hsurj : Function.Surjective φ := by
    rintro ⟨p, hp⟩
    rw [PlaneComplex.support, Set.mem_iUnion₂] at hp
    obtain ⟨σ, hσ, hpσ⟩ := hp
    obtain ⟨t, ht, hσt, htcard⟩ := hpure σ hσ
    have hpt : p ∈ K.cellCarrier t := by
      rw [PlaneComplex.cellCarrier] at hpσ ⊢
      exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hσt)) hpσ
    have htcells : t ∈ K.cells := Finset.mem_filter.mpr ⟨ht, htcard⟩
    obtain ⟨x, hxsupp, hx0, hx1, hxeval⟩ := K.exists_weights_of_mem_cellCarrier hpt
    exact ⟨⟨x, ⟨hx0, hx1⟩, t, htcells, hxsupp⟩, Subtype.ext hxeval⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) hcont
@[simp] theorem PlaneComplex.realizationHomeomorph_apply (K : PlaneComplex)
    (hpure : K.IsPure2) (x : GeometricRealization K.Vertex K.cells) :
    ((K.realizationHomeomorph hpure) x).1 = K.baryEval x.1 := rfl
theorem PlaneComplex.toGeometricTriangulation (K : PlaneComplex) (hpure : K.IsPure2) :
    Nonempty (GeometricTriangulation K.support) := by
  exact ⟨{ Vertex := K.Vertex
           faces := K.cells
           faces_card := fun t ht => K.card_of_mem_cells ht
           homeo := K.realizationHomeomorph hpure }⟩
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

section
/- LineSubdivision -/
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open scoped Topology Pointwise
noncomputable def affineBasisOfTriangle (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) :
    AffineBasis (Fin 3) ℝ Plane where
  toFun := p
  ind' := hp
  tot' := (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
    simp [Plane])
namespace TriangleMesh
variable (M : TriangleMesh)
abbrev Triangle := {t : Finset M.Vertex // t ∈ M.triangles}
noncomputable def triangleEquiv (t : M.Triangle) : t.1 ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, M.card_triangle t.1 t.2])
noncomputable def orderedVertex (t : M.Triangle) : Fin 3 → M.Vertex :=
  fun i => ((M.triangleEquiv t).symm i).1
theorem orderedVertex_affineIndependent (t : M.Triangle) :
    AffineIndependent ℝ (M.position ∘ M.orderedVertex t) := by
  let e : Fin 3 ≃ t.1 := (M.triangleEquiv t).symm
  have h := (affineIndependent_equiv e).mpr (M.affineIndependent_triangle t.1 t.2)
  have heq : ((fun v : t.1 => M.position v) ∘ e) =
      M.position ∘ M.orderedVertex t := by
    rfl
  rw [← heq]
  exact h
end TriangleMesh
end LeanEval.Topology.ClassificationOfSurfaces.Moise

end

section
/- IntrinsicComplex -/
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
structure IntrinsicTwoComplex where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  faces : Finset (Finset Vertex)
  faces_card : ∀ t ∈ faces, t.card = 3
instance (T : IntrinsicTwoComplex) : Fintype T.Vertex := T.vertexFintype
instance (T : IntrinsicTwoComplex) : DecidableEq T.Vertex := T.vertexDecidableEq
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
abbrev realization : Type :=
  GeometricRealization K.Vertex K.faces
def ambientFaceCarrier (t : Finset K.Vertex) : Set (K.Vertex → ℝ) :=
  {x | x ∈ stdSimplex ℝ K.Vertex ∧ ∀ v ∉ t, x v = 0}
def faceCarrier (t : Finset K.Vertex) : Set K.realization :=
  {x | ∀ v ∉ t, x.1 v = 0}
theorem mem_realization_iff (x : K.Vertex → ℝ) :
    x ∈ GeometricRealization K.Vertex K.faces ↔
      ∃ t ∈ K.faces, x ∈ K.ambientFaceCarrier t := by
  simp only [GeometricRealization, ambientFaceCarrier, Set.mem_setOf_eq]
  tauto
theorem mem_faceCarrier_iff (t : Finset K.Vertex) (x : K.realization) :
    x ∈ K.faceCarrier t ↔ ∀ v ∉ t, x.1 v = 0 :=
  Iff.rfl
theorem faceCarrier_eq_preimage (t : Finset K.Vertex) :
    K.faceCarrier t = Subtype.val ⁻¹' K.ambientFaceCarrier t := by
  ext x
  simp only [faceCarrier, ambientFaceCarrier, Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · exact fun hx => ⟨x.2.1, hx⟩
  · exact fun hx => hx.2
theorem faceCarrier_closed (t : Finset K.Vertex) : IsClosed (K.faceCarrier t) := by
  rw [K.faceCarrier_eq_preimage t]
  have hclosed : IsClosed (K.ambientFaceCarrier t) := by
    have hrepr : K.ambientFaceCarrier t =
        stdSimplex ℝ K.Vertex ∩ ⋂ v ∈ {v : K.Vertex | v ∉ t},
          {x : K.Vertex → ℝ | x v = 0} := by
      ext x
      simp [ambientFaceCarrier]
    rw [hrepr]
    exact (isClosed_stdSimplex ℝ K.Vertex).inter
      (isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const)
  exact hclosed.preimage continuous_subtype_val
theorem realization_eq_iUnion_faceCarrier :
    (Set.univ : Set K.realization) = ⋃ t : {t // t ∈ K.faces}, K.faceCarrier t.1 := by
  apply Set.Subset.antisymm
  · intro x _
    rcases x.2.2 with ⟨t, ht, hxt⟩
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hxt⟩
  · exact Set.subset_univ _
def edges : Finset (Finset K.Vertex) :=
  K.faces.biUnion fun t => t.powersetCard 2
def HasSurfaceEdgeValence : Prop :=
  ∀ e ∈ K.edges, (K.faces.filter fun t => e ⊆ t).card ≤ 2
theorem card_of_mem_edges {e : Finset K.Vertex} (he : e ∈ K.edges) : e.card = 2 := by
  rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
  exact (Finset.mem_powersetCard.mp het).2
theorem exists_face_of_mem_edges {e : Finset K.Vertex} (he : e ∈ K.edges) :
    ∃ t ∈ K.faces, e ⊆ t := by
  rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
  exact ⟨t, ht, (Finset.mem_powersetCard.mp het).1⟩
abbrev Edge : Type := {e : Finset K.Vertex // e ∈ K.edges}
abbrev oneSkeleton : Set K.realization :=
  {x | ∃ e : K.Edge, x ∈ K.faceCarrier e.1}
theorem mem_oneSkeleton_iff (x : K.realization) :
    x ∈ K.oneSkeleton ↔ ∃ e : K.Edge, x ∈ K.faceCarrier e.1 :=
  Iff.rfl
theorem faceCarrier_edge_subset_oneSkeleton (e : K.Edge) :
    K.faceCarrier e.1 ⊆ K.oneSkeleton :=
  fun _ hx => ⟨e, hx⟩
theorem oneSkeleton_eq_iUnion_faceCarrier :
    K.oneSkeleton = ⋃ e : K.Edge, K.faceCarrier e.1 := by
  ext x
  simp [oneSkeleton]
theorem oneSkeleton_closed : IsClosed K.oneSkeleton := by
  rw [K.oneSkeleton_eq_iUnion_faceCarrier]
  exact isClosed_iUnion_of_finite fun e => K.faceCarrier_closed e.1
abbrev Face : Type := {t : Finset K.Vertex // t ∈ K.faces}
noncomputable def faceVertexEquiv (t : K.Face) : Fin 3 ≃ t.1 :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, K.faces_card t.1 t.2])
noncomputable def faceVertex (t : K.Face) (i : ZMod 3) : K.Vertex :=
  (K.faceVertexEquiv t ((ZMod.finEquiv 3).symm i)).1
theorem faceVertex_mem (t : K.Face) (i : ZMod 3) : K.faceVertex t i ∈ t.1 :=
  (K.faceVertexEquiv t ((ZMod.finEquiv 3).symm i)).2
theorem faceVertex_injective (t : K.Face) : Function.Injective (K.faceVertex t) := by
  intro i j hij
  apply (ZMod.finEquiv 3).symm.injective
  apply (K.faceVertexEquiv t).injective
  exact Subtype.ext hij
theorem faceVertex_ne_next (t : K.Face) (i : ZMod 3) :
    K.faceVertex t i ≠ K.faceVertex t (i + 1) := by
  intro h
  have hi : i = i + 1 := K.faceVertex_injective t h
  have hone : (0 : ZMod 3) = 1 := by
    calc
      0 = i - i := by abel
      _ = (i + 1) - i := congrArg (fun z => z - i) hi
      _ = 1 := by abel
  exact (by decide : (0 : ZMod 3) ≠ 1) hone
theorem faceVertex_ne_add_two (t : K.Face) (i : ZMod 3) :
    K.faceVertex t i ≠ K.faceVertex t (i + 2) := by
  intro h
  have hi : i = i + 2 := K.faceVertex_injective t h
  have htwo : (0 : ZMod 3) = 2 := by
    calc
      0 = i - i := by abel
      _ = (i + 2) - i := congrArg (fun z => z - i) hi
      _ = 2 := by abel
  exact (by decide : (0 : ZMod 3) ≠ 2) htwo
noncomputable def faceEdge (t : K.Face) (i : ZMod 3) : K.Edge := by
  refine ⟨{K.faceVertex t i, K.faceVertex t (i + 1)}, ?_⟩
  rw [edges]
  apply Finset.mem_biUnion.mpr
  refine ⟨t.1, t.2, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact K.faceVertex_mem t i
    · exact K.faceVertex_mem t (i + 1)
  · simp [K.faceVertex_ne_next t i]
@[simp] theorem faceEdge_val (t : K.Face) (i : ZMod 3) :
    (K.faceEdge t i).1 = {K.faceVertex t i, K.faceVertex t (i + 1)} := rfl
theorem faceEdge_inter_next (t : K.Face) (i : ZMod 3) :
    (K.faceEdge t i).1 ∩ (K.faceEdge t (i + 1)).1 =
      {K.faceVertex t (i + 1)} := by
  ext v
  simp only [faceEdge_val, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton, add_assoc, one_add_one_eq_two]
  constructor
  · rintro ⟨hvi | hvi, hvnext | hvtwo⟩
    · exact (K.faceVertex_ne_next t i (hvi.symm.trans hvnext)).elim
    · exact (K.faceVertex_ne_add_two t i (hvi.symm.trans hvtwo)).elim
    · exact hvi
    · exact hvi
  · intro hv
    exact ⟨Or.inr hv, Or.inl hv⟩
theorem faceEdge_ne_next (t : K.Face) (i : ZMod 3) :
    K.faceEdge t i ≠ K.faceEdge t (i + 1) := by
  intro h
  have hval := congrArg (fun e : K.Edge => e.1) h
  have hmem : K.faceVertex t i ∈ (K.faceEdge t (i + 1)).1 := by
    rw [← hval]
    simp
  simp only [faceEdge_val, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hi | hi
  · exact K.faceVertex_ne_next t i hi
  · have hz : i = i + 2 := K.faceVertex_injective t (by
        simpa only [one_add_one_eq_two, add_assoc] using hi)
    have htwo : (0 : ZMod 3) = 2 := by
      calc
        0 = i - i := by abel
        _ = (i + 2) - i := congrArg (fun z => z - i) hz
        _ = 2 := by abel
    exact (by decide : (0 : ZMod 3) ≠ 2) htwo
abbrev UsedVertex : Type := {v : K.Vertex // ∃ t ∈ K.faces, v ∈ t}
noncomputable def faceUsedVertex (t : K.Face) (i : ZMod 3) : K.UsedVertex :=
  ⟨K.faceVertex t i, t.1, t.2, K.faceVertex_mem t i⟩
noncomputable def usedVertexParent (v : K.UsedVertex) : Finset K.Vertex :=
  Classical.choose v.2
theorem usedVertexParent_mem (v : K.UsedVertex) : K.usedVertexParent v ∈ K.faces :=
  (Classical.choose_spec v.2).1
theorem usedVertex_mem_parent (v : K.UsedVertex) : v.1 ∈ K.usedVertexParent v :=
  (Classical.choose_spec v.2).2
noncomputable def vertexPoint (v : K.UsedVertex) : K.realization :=
  ⟨Pi.single v.1 1, single_mem_stdSimplex ℝ v.1, by
    refine ⟨K.usedVertexParent v, K.usedVertexParent_mem v, ?_⟩
    intro w hw
    have hwv : w ≠ v.1 := by
      intro h
      subst w
      exact hw (K.usedVertex_mem_parent v)
    simp [hwv]⟩
theorem injective_vertexPoint : Function.Injective K.vertexPoint := by
  intro v w hvw
  apply Subtype.ext
  by_contra hvw'
  have hcoord := congrArg (fun x : K.realization => x.1 v.1) hvw
  simp [vertexPoint, hvw'] at hcoord
theorem vertexPoint_mem_faceCarrier_iff (v : K.UsedVertex) (s : Finset K.Vertex) :
    K.vertexPoint v ∈ K.faceCarrier s ↔ v.1 ∈ s := by
  constructor
  · intro hv
    by_contra hvs
    have := hv v.1 hvs
    simp [vertexPoint] at this
  · intro hvs w hw
    have hwv : w ≠ v.1 := by
      intro h
      subst w
      exact hw hvs
    simp [vertexPoint, hwv]
noncomputable def edgeParent (e : K.Edge) : Finset K.Vertex :=
  Classical.choose (K.exists_face_of_mem_edges e.2)
theorem edgeParent_mem (e : K.Edge) : K.edgeParent e ∈ K.faces :=
  (Classical.choose_spec (K.exists_face_of_mem_edges e.2)).1
theorem edge_subset_parent (e : K.Edge) : e.1 ⊆ K.edgeParent e :=
  (Classical.choose_spec (K.exists_face_of_mem_edges e.2)).2
noncomputable def edgeFirst (e : K.Edge) : K.Vertex :=
  (Finset.card_eq_two.mp (K.card_of_mem_edges e.2)).choose
noncomputable def edgeSecond (e : K.Edge) : K.Vertex :=
  (Finset.card_eq_two.mp (K.card_of_mem_edges e.2)).choose_spec.choose
theorem edgeFirst_ne_edgeSecond (e : K.Edge) : K.edgeFirst e ≠ K.edgeSecond e :=
  (Finset.card_eq_two.mp (K.card_of_mem_edges e.2)).choose_spec.choose_spec.1
theorem edge_eq_pair (e : K.Edge) : e.1 = {K.edgeFirst e, K.edgeSecond e} :=
  (Finset.card_eq_two.mp (K.card_of_mem_edges e.2)).choose_spec.choose_spec.2
theorem edgeFirst_mem (e : K.Edge) : K.edgeFirst e ∈ e.1 := by
  rw [K.edge_eq_pair e]
  simp
theorem edgeSecond_mem (e : K.Edge) : K.edgeSecond e ∈ e.1 := by
  rw [K.edge_eq_pair e]
  simp
noncomputable def edgeVertexPoint (e : K.Edge) (v : K.Vertex) (hv : v ∈ e.1) :
    K.realization :=
  ⟨Pi.single v 1, single_mem_stdSimplex ℝ v, by
    refine ⟨K.edgeParent e, K.edgeParent_mem e, ?_⟩
    intro w hw
    have hwv : w ≠ v := by
      intro h
      subst w
      exact hw (K.edge_subset_parent e hv)
    simp [hwv]⟩
theorem edgeVertexPoint_eq_vertexPoint (e : K.Edge) (v : K.Vertex) (hv : v ∈ e.1) :
    K.edgeVertexPoint e v hv = K.vertexPoint
      ⟨v, K.edgeParent e, K.edgeParent_mem e, K.edge_subset_parent e hv⟩ := by
  apply Subtype.ext
  rfl
noncomputable def edgeFirstPoint (e : K.Edge) : K.realization :=
  K.edgeVertexPoint e (K.edgeFirst e) (K.edgeFirst_mem e)
noncomputable def edgeSecondPoint (e : K.Edge) : K.realization :=
  K.edgeVertexPoint e (K.edgeSecond e) (K.edgeSecond_mem e)
noncomputable def edgeFirstUsed (e : K.Edge) : K.UsedVertex :=
  ⟨K.edgeFirst e, K.edgeParent e, K.edgeParent_mem e,
    K.edge_subset_parent e (K.edgeFirst_mem e)⟩
noncomputable def edgeSecondUsed (e : K.Edge) : K.UsedVertex :=
  ⟨K.edgeSecond e, K.edgeParent e, K.edgeParent_mem e,
    K.edge_subset_parent e (K.edgeSecond_mem e)⟩
theorem edgeFirstUsed_ne_edgeSecondUsed (e : K.Edge) :
    K.edgeFirstUsed e ≠ K.edgeSecondUsed e := by
  intro h
  exact K.edgeFirst_ne_edgeSecond e (congrArg Subtype.val h)
theorem vertexPoint_edgeFirstUsed (e : K.Edge) :
    K.vertexPoint (K.edgeFirstUsed e) = K.edgeFirstPoint e := by
  apply Subtype.ext
  rfl
theorem vertexPoint_edgeSecondUsed (e : K.Edge) :
    K.vertexPoint (K.edgeSecondUsed e) = K.edgeSecondPoint e := by
  apply Subtype.ext
  rfl
theorem edgeFirstPoint_eq_vertexPoint_of_eq (e : K.Edge) (v : K.UsedVertex)
    (h : K.edgeFirst e = v.1) :
    K.edgeFirstPoint e = K.vertexPoint v := by
  apply Subtype.ext
  simp [edgeFirstPoint, edgeVertexPoint, vertexPoint, h]
theorem edgeSecondPoint_eq_vertexPoint_of_eq (e : K.Edge) (v : K.UsedVertex)
    (h : K.edgeSecond e = v.1) :
    K.edgeSecondPoint e = K.vertexPoint v := by
  apply Subtype.ext
  simp [edgeSecondPoint, edgeVertexPoint, vertexPoint, h]
theorem faceEdge_endpoint_order (t : K.Face) (i : ZMod 3) :
    (K.edgeFirst (K.faceEdge t i) = K.faceVertex t i ∧
        K.edgeSecond (K.faceEdge t i) = K.faceVertex t (i + 1)) ∨
      (K.edgeFirst (K.faceEdge t i) = K.faceVertex t (i + 1) ∧
        K.edgeSecond (K.faceEdge t i) = K.faceVertex t i) := by
  have hfirst := K.edgeFirst_mem (K.faceEdge t i)
  have hsecond := K.edgeSecond_mem (K.faceEdge t i)
  rw [K.faceEdge_val t i] at hfirst hsecond
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfirst hsecond
  rcases hfirst with hfirst | hfirst <;> rcases hsecond with hsecond | hsecond
  · exact (K.edgeFirst_ne_edgeSecond (K.faceEdge t i) (hfirst.trans hsecond.symm)).elim
  · exact Or.inl ⟨hfirst, hsecond⟩
  · exact Or.inr ⟨hfirst, hsecond⟩
  · exact (K.edgeFirst_ne_edgeSecond (K.faceEdge t i) (hfirst.trans hsecond.symm)).elim
noncomputable def edgePath (e : K.Edge) (r : Set.Icc (0 : ℝ) 1) : K.realization := by
  let x := AffineMap.lineMap (K.edgeFirstPoint e).1 (K.edgeSecondPoint e).1 r.1
  refine ⟨x, ?_, ?_⟩
  · exact convex_stdSimplex ℝ K.Vertex |>.lineMap_mem
      (K.edgeFirstPoint e).2.1 (K.edgeSecondPoint e).2.1 r.2
  · refine ⟨K.edgeParent e, K.edgeParent_mem e, ?_⟩
    intro w hw
    have hwFirst : w ≠ K.edgeFirst e := by
      intro h
      subst w
      exact hw (K.edge_subset_parent e (K.edgeFirst_mem e))
    have hwSecond : w ≠ K.edgeSecond e := by
      intro h
      subst w
      exact hw (K.edge_subset_parent e (K.edgeSecond_mem e))
    simp [x, edgeFirstPoint, edgeSecondPoint, edgeVertexPoint,
      AffineMap.lineMap_apply_module, hwFirst, hwSecond]
theorem continuous_edgePath (e : K.Edge) : Continuous (K.edgePath e) := by
  apply Continuous.subtype_mk
  exact (AffineMap.lineMap (k := ℝ) (K.edgeFirstPoint e).1
    (K.edgeSecondPoint e).1).continuous_of_finiteDimensional.comp continuous_subtype_val
theorem edgePath_zero (e : K.Edge) :
    K.edgePath e ⟨0, by simp⟩ = K.edgeFirstPoint e := by
  apply Subtype.ext
  simp [edgePath, AffineMap.lineMap_apply_module]
theorem edgePath_one (e : K.Edge) :
    K.edgePath e ⟨1, by simp⟩ = K.edgeSecondPoint e := by
  apply Subtype.ext
  simp [edgePath, AffineMap.lineMap_apply_module]
@[simp] theorem edgePath_apply_first (e : K.Edge) (r : Set.Icc (0 : ℝ) 1) :
    (K.edgePath e r).1 (K.edgeFirst e) = 1 - r.1 := by
  simp [edgePath, edgeFirstPoint, edgeSecondPoint, edgeVertexPoint,
    AffineMap.lineMap_apply_module, K.edgeFirst_ne_edgeSecond e]
@[simp] theorem edgePath_apply_second (e : K.Edge) (r : Set.Icc (0 : ℝ) 1) :
    (K.edgePath e r).1 (K.edgeSecond e) = r.1 := by
  simp [edgePath, edgeFirstPoint, edgeSecondPoint, edgeVertexPoint,
    AffineMap.lineMap_apply_module, K.edgeFirst_ne_edgeSecond e]
theorem injective_edgePath (e : K.Edge) : Function.Injective (K.edgePath e) := by
  intro r s hrs
  apply Subtype.ext
  have hcoord := congrArg (fun x : K.realization => x.1 (K.edgeSecond e)) hrs
  simpa using hcoord
noncomputable def mappedEdgePath (h : K.realization → Plane) (e : K.Edge) :
    Set.Icc (0 : ℝ) 1 → Plane :=
  h ∘ K.edgePath e
theorem continuous_mappedEdgePath {h : K.realization → Plane} (hh : Continuous h)
    (e : K.Edge) : Continuous (K.mappedEdgePath h e) :=
  hh.comp (K.continuous_edgePath e)
theorem injective_mappedEdgePath {h : K.realization → Plane} (hh : Function.Injective h)
    (e : K.Edge) : Function.Injective (K.mappedEdgePath h e) :=
  hh.comp (K.injective_edgePath e)
theorem mappedEdgePath_zero (h : K.realization → Plane) (e : K.Edge) :
    K.mappedEdgePath h e ⟨0, by simp⟩ = h (K.edgeFirstPoint e) := by
  change h (K.edgePath e ⟨0, by simp⟩) = _
  rw [K.edgePath_zero e]
theorem mappedEdgePath_one (h : K.realization → Plane) (e : K.Edge) :
    K.mappedEdgePath h e ⟨1, by simp⟩ = h (K.edgeSecondPoint e) := by
  change h (K.edgePath e ⟨1, by simp⟩) = _
  rw [K.edgePath_one e]
theorem faceCarrier_inter (s t : Finset K.Vertex) :
    K.faceCarrier s ∩ K.faceCarrier t = K.faceCarrier (s ∩ t) := by
  ext x
  constructor
  · rintro ⟨hs, ht⟩ v hv
    simp only [Finset.mem_inter, not_and_or] at hv
    exact hv.elim (hs v) (ht v)
  · intro hst
    constructor
    · intro v hv
      exact hst v (by simp [hv])
    · intro v hv
      exact hst v (by simp [hv])
theorem range_edgePath (e : K.Edge) :
    Set.range (K.edgePath e) = K.faceCarrier e.1 := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩ v hv
    have hvFirst : v ≠ K.edgeFirst e := by
      intro h
      subst v
      exact hv (K.edgeFirst_mem e)
    have hvSecond : v ≠ K.edgeSecond e := by
      intro h
      subst v
      exact hv (K.edgeSecond_mem e)
    simp [edgePath, edgeFirstPoint, edgeSecondPoint, edgeVertexPoint,
      AffineMap.lineMap_apply_module, hvFirst, hvSecond]
  · intro hx
    let r : Set.Icc (0 : ℝ) 1 :=
      ⟨x.1 (K.edgeSecond e), mem_Icc_of_mem_stdSimplex x.2.1 (K.edgeSecond e)⟩
    refine ⟨r, Subtype.ext ?_⟩
    funext v
    by_cases hvFirst : v = K.edgeFirst e
    · subst v
      rw [K.edgePath_apply_first]
      have hsumPair : x.1 (K.edgeFirst e) + x.1 (K.edgeSecond e) = 1 := by
        calc
          x.1 (K.edgeFirst e) + x.1 (K.edgeSecond e) = ∑ w ∈ e.1, x.1 w := by
            rw [K.edge_eq_pair e]
            simp [K.edgeFirst_ne_edgeSecond e]
          _ = ∑ w, x.1 w := Finset.sum_subset (Finset.subset_univ e.1)
            (fun w _ hw => hx w hw)
          _ = 1 := x.2.1.2
      dsimp [r]
      linarith
    · by_cases hvSecond : v = K.edgeSecond e
      · subst v
        rw [K.edgePath_apply_second]
      · have hv : v ∉ e.1 := by
          rw [K.edge_eq_pair e]
          simp [hvFirst, hvSecond]
        rw [hx v hv]
        simp [edgePath, edgeFirstPoint, edgeSecondPoint, edgeVertexPoint,
          AffineMap.lineMap_apply_module, hvFirst, hvSecond]
theorem disjoint_edgePath_image_Ioo {e d : K.Edge} (hed : e ≠ d) :
    Disjoint (K.edgePath e '' {r : Set.Icc (0 : ℝ) 1 | 0 < r.1 ∧ r.1 < 1})
      (K.edgePath d '' {r : Set.Icc (0 : ℝ) 1 | 0 < r.1 ∧ r.1 < 1}) := by
  rw [Set.disjoint_left]
  rintro x ⟨r, hr, rfl⟩ ⟨s, hs, hpaths⟩
  change 0 < r.1 ∧ r.1 < 1 at hr
  change 0 < s.1 ∧ s.1 < 1 at hs
  have hsCarrier : K.edgePath d s ∈ K.faceCarrier d.1 := by
    rw [← K.range_edgePath d]
    exact ⟨s, rfl⟩
  have hedSubset : e.1 ⊆ d.1 := by
    intro v hv
    by_contra hvd
    have hzero : (K.edgePath d s).1 v = 0 := hsCarrier v hvd
    have hcoord := congrArg (fun y : K.realization => y.1 v) hpaths
    have hpositive : 0 < (K.edgePath e r).1 v := by
      rw [K.edge_eq_pair e] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [K.edgePath_apply_first]
        exact sub_pos.mpr hr.2
      · rw [K.edgePath_apply_second]
        exact hr.1
    linarith
  have hedge : e.1 = d.1 := Finset.eq_of_subset_of_card_le hedSubset (by
    rw [K.card_of_mem_edges e.2, K.card_of_mem_edges d.2])
  exact hed (Subtype.ext hedge)
theorem faceCarrier_empty : K.faceCarrier ∅ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hsum := x.2.1.2
  have hzero : ∀ v, x.1 v = 0 := by
    intro v
    exact hx v (Finset.notMem_empty v)
  simp_rw [hzero] at hsum
  norm_num at hsum
theorem eq_vertexPoint_of_mem_faceCarrier_singleton
    (v : K.UsedVertex) (x : K.realization)
    (hx : x ∈ K.faceCarrier ({v.1} : Finset K.Vertex)) :
    x = K.vertexPoint v := by
  have hxv : x.1 v.1 = 1 := by
    have hsum := x.2.1.2
    rw [Finset.sum_eq_single v.1] at hsum
    · exact hsum
    · intro w _ hwv
      exact hx w (by simp [hwv])
    · intro hv
      exact False.elim (hv (Finset.mem_univ v.1))
  apply Subtype.ext
  funext w
  by_cases hwv : w = v.1
  · subst w
    simp [vertexPoint, hxv]
  · simp [vertexPoint, hwv, hx w (by simp [hwv])]
theorem exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
    (t : K.Face) {s : Finset K.Vertex} (hst : s ⊆ t.1)
    (hcard : s.card ≤ 1) {x : K.realization}
    (hx : x ∈ K.faceCarrier s) :
    ∃ v : K.UsedVertex, x = K.vertexPoint v := by
  have hsNonempty : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hs
    subst s
    rw [K.faceCarrier_empty] at hx
    exact hx
  have hsCard : s.card = 1 := by
    have := Finset.card_pos.mpr hsNonempty
    omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsCard
  have hvt : v ∈ t.1 := hst (by simp)
  let vUsed : K.UsedVertex := ⟨v, t.1, t.2, hvt⟩
  exact ⟨vUsed, K.eq_vertexPoint_of_mem_faceCarrier_singleton vUsed x (by
    simpa [vUsed] using hx)⟩
theorem range_mappedEdgePath (h : K.realization → Plane) (e : K.Edge) :
    Set.range (K.mappedEdgePath h e) = h '' K.faceCarrier e.1 := by
  ext y
  constructor
  · rintro ⟨r, rfl⟩
    have hr : K.edgePath e r ∈ K.faceCarrier e.1 := by
      rw [← K.range_edgePath e]
      exact ⟨r, rfl⟩
    exact ⟨K.edgePath e r, hr, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← K.range_edgePath e] at hx
    rcases hx with ⟨r, rfl⟩
    exact ⟨r, rfl⟩
theorem isCompact_range_mappedEdgePath {h : K.realization → Plane} (hh : Continuous h)
    (e : K.Edge) : IsCompact (Set.range (K.mappedEdgePath h e)) := by
  exact isCompact_range (K.continuous_mappedEdgePath hh e)
theorem disjoint_range_mappedEdgePath {h : K.realization → Plane}
    (hh : Function.Injective h) {e d : K.Edge} (hed : Disjoint e.1 d.1) :
    Disjoint (Set.range (K.mappedEdgePath h e))
      (Set.range (K.mappedEdgePath h d)) := by
  rw [K.range_mappedEdgePath h e, K.range_mappedEdgePath h d,
    Set.disjoint_iff_inter_eq_empty, ← Set.image_inter hh,
    K.faceCarrier_inter e.1 d.1]
  have hinter : e.1 ∩ d.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hed
  rw [hinter, K.faceCarrier_empty, Set.image_empty]
def IsAffineOnSetTo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : K.realization → E) (A : Set K.realization) : Prop :=
  ∃ a : (K.Vertex → ℝ) →ᵃ[ℝ] E,
    ∀ x : K.realization, x ∈ A → f x = a x.1
theorem IsAffineOnSetTo.mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : K.realization → E} {A B : Set K.realization}
    (hf : K.IsAffineOnSetTo f A) (hBA : B ⊆ A) :
    K.IsAffineOnSetTo f B := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x hx => ha x (hBA hx)⟩
abbrev IsAffineOnSet (f : K.realization → Plane) (A : Set K.realization) : Prop :=
  K.IsAffineOnSetTo f A
theorem IsAffineOnSet.continuousOn {f : K.realization → Plane}
    {A : Set K.realization} (hf : K.IsAffineOnSet f A) :
    ContinuousOn f A := by
  obtain ⟨a, ha⟩ := hf
  exact (a.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
    fun x hx => ha x hx
def IsAffineOnFaceTo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : K.realization → E) (t : Finset K.Vertex) : Prop :=
  ∃ a : (K.Vertex → ℝ) →ᵃ[ℝ] E,
    ∀ x : K.realization, x ∈ K.faceCarrier t → f x = a x.1
abbrev IsAffineOnFace (f : K.realization → Plane) (t : Finset K.Vertex) : Prop :=
  K.IsAffineOnFaceTo f t
theorem IsAffineOnFace.continuousOn {f : K.realization → Plane}
    {t : Finset K.Vertex} (hf : K.IsAffineOnFace f t) :
    ContinuousOn f (K.faceCarrier t) := by
  obtain ⟨a, ha⟩ := hf
  exact (a.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
    fun x hx => ha x hx
structure Subdivision where
  refined : IntrinsicTwoComplex
  homeo : refined.realization ≃ₜ K.realization
  affineOnFace : ∀ t ∈ refined.faces,
    ∃ a : (refined.Vertex → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ),
      ∀ x : refined.realization, x ∈ refined.faceCarrier t → (homeo x).1 = a x.1
  subordinate : ∀ t ∈ refined.faces,
    ∃ u ∈ K.faces, ∀ x : refined.realization,
      x ∈ refined.faceCarrier t → homeo x ∈ K.faceCarrier u
namespace Subdivision
noncomputable def refl : K.Subdivision where
  refined := K
  homeo := Homeomorph.refl K.realization
  affineOnFace := by
    intro t ht
    refine ⟨AffineMap.id ℝ (K.Vertex → ℝ), ?_⟩
    intro x hx
    rfl
  subordinate := by
    intro t ht
    exact ⟨t, ht, fun x hx => hx⟩
@[simp] theorem refl_refined : (refl K).refined = K := rfl
noncomputable def trans {K : IntrinsicTwoComplex}
    (R : K.Subdivision) (Q : R.refined.Subdivision) : K.Subdivision where
  refined := Q.refined
  homeo := Q.homeo.trans R.homeo
  affineOnFace := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := Q.subordinate t ht
    obtain ⟨a, ha⟩ := Q.affineOnFace t ht
    obtain ⟨b, hb⟩ := R.affineOnFace u hu
    refine ⟨b.comp a, ?_⟩
    intro x hx
    rw [AffineMap.comp_apply]
    change (R.homeo (Q.homeo x)).1 = b (a x.1)
    rw [hb (Q.homeo x) (htu x hx), ha x hx]
  subordinate := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := Q.subordinate t ht
    obtain ⟨s, hs, hus⟩ := R.subordinate u hu
    exact ⟨s, hs, fun x hx => hus (Q.homeo x) (htu x hx)⟩
@[simp] theorem trans_refined (R : K.Subdivision) (Q : R.refined.Subdivision) :
    (R.trans Q).refined = Q.refined := rfl
theorem trans_homeo_apply (R : K.Subdivision) (Q : R.refined.Subdivision)
    (x : Q.refined.realization) :
    (R.trans Q).homeo x = R.homeo (Q.homeo x) := rfl
end Subdivision
def IsPLMap (f : K.realization → Plane) : Prop :=
  ∃ R : K.Subdivision,
    ∀ t ∈ R.refined.faces, R.refined.IsAffineOnFace (f ∘ R.homeo) t
def IsPLMapTo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : K.realization → E) : Prop :=
  ∃ R : K.Subdivision,
    ∀ t ∈ R.refined.faces, R.refined.IsAffineOnFaceTo (f ∘ R.homeo) t
theorem isPLMap_iff_isPLMapTo (f : K.realization → Plane) :
    K.IsPLMap f ↔ K.IsPLMapTo f :=
  Iff.rfl
namespace IsPLMap
theorem continuous {f : K.realization → Plane} (hf : K.IsPLMap f) : Continuous f := by
  obtain ⟨R, hR⟩ := hf
  have hclosed : ∀ t : {t // t ∈ R.refined.faces},
      IsClosed (R.refined.faceCarrier t.1) :=
    fun t => R.refined.faceCarrier_closed t.1
  have hlocal : ∀ t : {t // t ∈ R.refined.faces},
      ContinuousOn (f ∘ R.homeo) (R.refined.faceCarrier t.1) :=
    fun t => (hR t.1 t.2).continuousOn
  let carriers : {t // t ∈ R.refined.faces} → Set R.refined.realization :=
    fun t => R.refined.faceCarrier t.1
  have hfinite : LocallyFinite carriers := locallyFinite_of_finite carriers
  have hcomp : Continuous (f ∘ R.homeo) :=
    hfinite.continuous R.refined.realization_eq_iUnion_faceCarrier.symm hclosed hlocal
  simpa only [Function.comp_def, R.homeo.apply_symm_apply] using
    hcomp.comp R.homeo.symm.continuous
end IsPLMap
theorem isPLMap_of_affine (f : K.realization → Plane)
    (a : (K.Vertex → ℝ) →ᵃ[ℝ] Plane)
    (ha : ∀ x : K.realization, f x = a x.1) : K.IsPLMap f := by
  refine ⟨Subdivision.refl K, ?_⟩
  intro t ht
  exact ⟨a, fun x hx => ha x⟩
noncomputable def barycentricMap (p : K.Vertex → Plane) (x : K.realization) : Plane :=
  ∑ v, x.1 v • p v
theorem barycentricMap_isPL (p : K.Vertex → Plane) :
    K.IsPLMap (K.barycentricMap p) := by
  let a : (K.Vertex → ℝ) →ₗ[ℝ] Plane :=
    ∑ v, (LinearMap.proj v).smulRight (p v)
  refine K.isPLMap_of_affine (K.barycentricMap p) a.toAffineMap ?_
  intro x
  simp [barycentricMap, a]
structure PLHomeomorph (L : IntrinsicTwoComplex) where
  toHomeomorph : K.realization ≃ₜ L.realization
  isPL_to : K.IsPLMapTo (fun x => (toHomeomorph x).1)
  isPL_inv : L.IsPLMapTo (fun x => (toHomeomorph.symm x).1)
namespace PLHomeomorph
noncomputable def refl : K.PLHomeomorph K where
  toHomeomorph := Homeomorph.refl K.realization
  isPL_to := by
    refine ⟨Subdivision.refl K, ?_⟩
    intro t ht
    refine ⟨AffineMap.id ℝ (K.Vertex → ℝ), ?_⟩
    intro x hx
    rfl
  isPL_inv := by
    refine ⟨Subdivision.refl K, ?_⟩
    intro t ht
    refine ⟨AffineMap.id ℝ (K.Vertex → ℝ), ?_⟩
    intro x hx
    rfl
@[simp] theorem refl_apply (x : K.realization) : (refl K).toHomeomorph x = x := rfl
end PLHomeomorph
noncomputable def Subdivision.toPLHomeomorph (R : K.Subdivision) :
    R.refined.PLHomeomorph K where
  toHomeomorph := R.homeo
  isPL_to := by
    refine ⟨Subdivision.refl R.refined, ?_⟩
    intro t ht
    obtain ⟨a, ha⟩ := R.affineOnFace t ht
    exact ⟨a, fun x hx => ha x hx⟩
  isPL_inv := by
    refine ⟨R, ?_⟩
    intro t ht
    refine ⟨AffineMap.id ℝ (R.refined.Vertex → ℝ), ?_⟩
    intro x hx
    exact congrArg Subtype.val (R.homeo.symm_apply_apply x)
theorem IsPLMap.of_subdivision (R : K.Subdivision) {f : K.realization → Plane}
    (hf : R.refined.IsPLMap (f ∘ R.homeo)) : K.IsPLMap f := by
  obtain ⟨Q, hQ⟩ := hf
  refine ⟨R.trans Q, ?_⟩
  intro t ht
  change Q.refined.IsAffineOnFace (fun x => f (R.homeo (Q.homeo x))) t
  exact hQ t ht
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

section
/- PolygonalJordan -/
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open scoped Topology Pointwise
structure PolygonalCircle where
  n : ℕ
  three_le : 3 ≤ n
  vertex : ZMod n → Plane
  adjacent_ne : ∀ i, vertex i ≠ vertex (i + 1)
  consecutive_inter : ∀ i,
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex (i + 1)) (vertex (i + 2)) =
      {vertex (i + 1)}
  nonadjacent_disjoint : ∀ i j, i ≠ j → i ≠ j + 1 → j ≠ i + 1 →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) = ∅
namespace PolygonalCircle
variable (J : PolygonalCircle)
def edgeSegment (i : ZMod J.n) : Set Plane :=
  segment ℝ (J.vertex i) (J.vertex (i + 1))
def carrier : Set Plane :=
  ⋃ i, J.edgeSegment i
end PolygonalCircle
end LeanEval.Topology.ClassificationOfSurfaces.Moise

end

section
/- IntrinsicMidpointSubdivision -/
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open scoped Topology Pointwise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
@[simp] theorem zmod3_add_two_add_one (i : ZMod 3) : i + 2 + 1 = i :=
  (by decide : ∀ i : ZMod 3, i + 2 + 1 = i) i
theorem exists_faceVertex_eq_of_mem (t : K.Face) {v : K.Vertex} (hv : v ∈ t.1) :
    ∃ i : ZMod 3, K.faceVertex t i = v := by
  let j : Fin 3 := (K.faceVertexEquiv t).symm ⟨v, hv⟩
  let i : ZMod 3 := ZMod.finEquiv 3 j
  refine ⟨i, ?_⟩
  simp [faceVertex, i, j]
theorem exists_faceEdge_eq_of_subset (t : K.Face) (e : K.Edge) (het : e.1 ⊆ t.1) :
    ∃ i : ZMod 3, K.faceEdge t i = e := by
  obtain ⟨i, hi⟩ := K.exists_faceVertex_eq_of_mem t (het (K.edgeFirst_mem e))
  obtain ⟨j, hj⟩ := K.exists_faceVertex_eq_of_mem t (het (K.edgeSecond_mem e))
  have hij : i ≠ j := by
    intro h
    apply K.edgeFirst_ne_edgeSecond e
    rw [← hi, ← hj, h]
  rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with
    h | h | h
  · exact (hij h.symm).elim
  · subst j
    refine ⟨i, ?_⟩
    apply Subtype.ext
    rw [K.faceEdge_val, K.edge_eq_pair, hi, hj]
  · subst j
    refine ⟨i + 2, ?_⟩
    apply Subtype.ext
    rw [K.faceEdge_val, K.edge_eq_pair]
    simp only [zmod3_add_two_add_one]
    rw [hi, hj]
    ext v
    simp [or_comm]
theorem faceEdge_subset_face (t : K.Face) (i : ZMod 3) :
    (K.faceEdge t i).1 ⊆ t.1 := by
  intro v hv
  simp only [K.faceEdge_val, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact K.faceVertex_mem t i
  · exact K.faceVertex_mem t (i + 1)
end IntrinsicTwoComplex
end LeanEval.Topology.ClassificationOfSurfaces.Moise

end

section
/- LocallyFiniteTriangulation -/
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
def extendFaceCoordinates {V : Type*} [DecidableEq V] (t : Finset V)
    (x : stdSimplex ℝ {v // v ∈ t}) : V → ℝ :=
  fun v ↦ if hv : v ∈ t then x ⟨v, hv⟩ else 0
@[simp] theorem extendFaceCoordinates_of_mem {V : Type*} [DecidableEq V]
    (t : Finset V) (x : stdSimplex ℝ {v // v ∈ t}) {v : V} (hv : v ∈ t) :
    extendFaceCoordinates t x v = x ⟨v, hv⟩ := by
  simp [extendFaceCoordinates, hv]
@[simp] theorem extendFaceCoordinates_of_notMem {V : Type*} [DecidableEq V]
    (t : Finset V) (x : stdSimplex ℝ {v // v ∈ t}) {v : V} (hv : v ∉ t) :
    extendFaceCoordinates t x v = 0 := by
  simp [extendFaceCoordinates, hv]
theorem stdSimplex_map_subtypeVal_eq_extendFaceCoordinates
    {V : Type*} [Fintype V] [DecidableEq V] (t : Finset V)
    (x : stdSimplex ℝ {v // v ∈ t}) :
    (stdSimplex.map Subtype.val x : V → ℝ) = extendFaceCoordinates t x := by
  funext v
  by_cases hv : v ∈ t
  · let w : {w // w ∈ t} := ⟨v, hv⟩
    rw [extendFaceCoordinates_of_mem t x hv]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hfilter : Finset.univ.filter (fun q : {q // q ∈ t} ↦ q.1 = v) = {w} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h ↦ Subtype.ext h
      · exact fun h ↦ congrArg Subtype.val h
    rw [hfilter]
    simp [w]
  · rw [extendFaceCoordinates_of_notMem t x hv]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hempty : Finset.univ.filter (fun w : {w // w ∈ t} ↦ w.1 = v) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hw ↦ hv (hw ▸ w.2)
    rw [hempty]
    simp
theorem extendFaceCoordinates_map_subset
    {V : Type*} [DecidableEq V] {e t : Finset V}
    (het : e ⊆ t) (x : stdSimplex ℝ {v // v ∈ e}) :
    extendFaceCoordinates t
        (stdSimplex.map (fun v : {v // v ∈ e} ↦ ⟨v.1, het v.2⟩) x) =
      extendFaceCoordinates e x := by
  funext v
  by_cases hve : v ∈ e
  · have hvt : v ∈ t := het hve
    rw [extendFaceCoordinates_of_mem t _ hvt,
      extendFaceCoordinates_of_mem e x hve]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    let w : {w // w ∈ e} := ⟨v, hve⟩
    have hfilter : Finset.univ.filter
        (fun q : {q // q ∈ e} ↦
          (⟨q.1, het q.2⟩ : {q // q ∈ t}) = ⟨v, hvt⟩) = {w} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        apply Subtype.ext
        simpa [w] using congrArg
          (fun z : {z // z ∈ t} ↦ z.1) h
      · intro h
        subst q
        rfl
    rw [hfilter]
    simp [w]
  · rw [extendFaceCoordinates_of_notMem e x hve]
    by_cases hvt : v ∈ t
    · rw [extendFaceCoordinates_of_mem t _ hvt]
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      have hempty : Finset.univ.filter
          (fun q : {q // q ∈ e} ↦
            (⟨q.1, het q.2⟩ : {q // q ∈ t}) = ⟨v, hvt⟩) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        apply hve
        have hval : q.1 = v := congrArg (fun z : {z // z ∈ t} ↦ z.1) h
        simpa [hval] using q.2
      rw [hempty]
      simp
    · rw [extendFaceCoordinates_of_notMem t _ hvt]
noncomputable def finsetMapSubtypeEquiv
    {A B : Type*}
    (e : A ↪ B) (t : Finset A) :
    {a // a ∈ t} ≃ {b // b ∈ t.map e} := by
  classical
  let f : {a // a ∈ t} → {b // b ∈ t.map e} :=
    fun a ↦ ⟨e a.1, Finset.mem_map.mpr
      ⟨a.1, a.2, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hab)
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp hb
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    exact hab
@[simp] theorem finsetMapSubtypeEquiv_apply_val
    {A B : Type*}
    (e : A ↪ B) (t : Finset A) (a : {a // a ∈ t}) :
    (finsetMapSubtypeEquiv e t a).1 = e a.1 := rfl
noncomputable def relabelFaceSimplex
    {A B : Type*}
    (e : A ↪ B) (t : Finset A)
    (x : stdSimplex ℝ {b // b ∈ t.map e}) :
    stdSimplex ℝ {a // a ∈ t} :=
  stdSimplex.map (finsetMapSubtypeEquiv e t).symm x
theorem relabelFaceSimplex_surjective
    {A B : Type*}
    (e : A ↪ B) (t : Finset A) :
    Function.Surjective (relabelFaceSimplex e t) := by
  classical
  intro x
  refine ⟨stdSimplex.map (finsetMapSubtypeEquiv e t) x, ?_⟩
  unfold relabelFaceSimplex
  rw [stdSimplex.map_comp_apply]
  have hcomp :
      (finsetMapSubtypeEquiv e t).symm ∘
          (finsetMapSubtypeEquiv e t) = id := by
    funext a
    exact (finsetMapSubtypeEquiv e t).symm_apply_apply a
  rw [hcomp, stdSimplex.map_id_apply]
theorem relabelFaceSimplex_extended_apply
    {A B : Type*}
    [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (t : Finset A)
    (x : stdSimplex ℝ {b // b ∈ t.map e}) (a : A) :
    extendFaceCoordinates t (relabelFaceSimplex e t x) a =
      extendFaceCoordinates (t.map e) x (e a) := by
  classical
  by_cases ha : a ∈ t
  · have hea : e a ∈ t.map e :=
      Finset.mem_map.mpr ⟨a, ha, rfl⟩
    rw [extendFaceCoordinates_of_mem t _ ha,
      extendFaceCoordinates_of_mem (t.map e) _ hea]
    simp only [relabelFaceSimplex, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply]
    let q : {b // b ∈ t.map e} := ⟨e a, hea⟩
    have hfilter :
        Finset.univ.filter
            (fun z : {b // b ∈ t.map e} ↦
              (finsetMapSubtypeEquiv e t).symm z = ⟨a, ha⟩) =
          {q} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hz
        apply (finsetMapSubtypeEquiv e t).symm.injective
        calc
          (finsetMapSubtypeEquiv e t).symm z = ⟨a, ha⟩ := hz
          _ = (finsetMapSubtypeEquiv e t).symm q := by
            rw [show q = finsetMapSubtypeEquiv e t ⟨a, ha⟩ by
              apply Subtype.ext
              rfl,
              (finsetMapSubtypeEquiv e t).symm_apply_apply]
      · intro hz
        subst z
        rw [show q = finsetMapSubtypeEquiv e t ⟨a, ha⟩ by
          apply Subtype.ext
          rfl,
          (finsetMapSubtypeEquiv e t).symm_apply_apply]
    rw [hfilter]
    simp [q]
  · have hea : e a ∉ t.map e := by
      intro hea
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hea
      exact ha (e.injective hba ▸ hb)
    rw [extendFaceCoordinates_of_notMem t _ ha,
      extendFaceCoordinates_of_notMem (t.map e) _ hea]
theorem relabelFaceSimplex_extended_eq_iff
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) {s t : Finset A}
    {x : stdSimplex ℝ {b // b ∈ s.map e}}
    {y : stdSimplex ℝ {b // b ∈ t.map e}} :
    extendFaceCoordinates s (relabelFaceSimplex e s x) =
        extendFaceCoordinates t (relabelFaceSimplex e t y) ↔
      extendFaceCoordinates (s.map e) x =
        extendFaceCoordinates (t.map e) y := by
  constructor
  · intro h
    funext b
    by_cases hb : b ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hb
      rw [← relabelFaceSimplex_extended_apply e s x a,
        ← relabelFaceSimplex_extended_apply e t y a,
        congrFun h a]
    · have hbs : b ∉ s.map e := by
        intro hbs
        obtain ⟨a, -, hab⟩ := Finset.mem_map.mp hbs
        exact hb ⟨a, hab⟩
      have hbt : b ∉ t.map e := by
        intro hbt
        obtain ⟨a, -, hab⟩ := Finset.mem_map.mp hbt
        exact hb ⟨a, hab⟩
      rw [extendFaceCoordinates_of_notMem _ _ hbs,
        extendFaceCoordinates_of_notMem _ _ hbt]
  · intro h
    funext a
    rw [relabelFaceSimplex_extended_apply e s x a,
      relabelFaceSimplex_extended_apply e t y a,
      congrFun h (e a)]
theorem sum_extendFaceCoordinates_relabelFaceSimplex
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (t : Finset A)
    (x : stdSimplex ℝ {b // b ∈ t.map e}) (F : B → ℝ) :
    (∑ b : B, extendFaceCoordinates (t.map e) x b * F b) =
      ∑ a : A,
        extendFaceCoordinates t (relabelFaceSimplex e t x) a *
          F (e a) := by
  classical
  calc
    (∑ b : B, extendFaceCoordinates (t.map e) x b * F b) =
        ∑ b ∈ t.map e,
          extendFaceCoordinates (t.map e) x b * F b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      rw [extendFaceCoordinates_of_notMem _ _ hb, zero_mul]
    _ = ∑ a ∈ t,
          extendFaceCoordinates (t.map e) x (e a) * F (e a) := by
      rw [Finset.sum_map]
    _ = ∑ a ∈ t,
          extendFaceCoordinates t (relabelFaceSimplex e t x) a *
            F (e a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [relabelFaceSimplex_extended_apply]
    _ = ∑ a : A,
          extendFaceCoordinates t (relabelFaceSimplex e t x) a *
            F (e a) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      rw [extendFaceCoordinates_of_notMem _ _ ha, zero_mul]
noncomputable def univMapSubtypeEquiv
    {A B : Type*} [Fintype A]
    (e : A ↪ B) :
    {b // b ∈ (Finset.univ : Finset A).map e} ≃ A :=
  (finsetMapSubtypeEquiv e Finset.univ).symm.trans
    { toFun := fun a ↦ a.1
      invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
noncomputable def relabelUnivSimplex
    {A B : Type*} [Fintype A]
    (e : A ↪ B)
    (x : stdSimplex ℝ {b // b ∈ (Finset.univ : Finset A).map e}) :
    stdSimplex ℝ A :=
  stdSimplex.map (univMapSubtypeEquiv e) x
theorem relabelUnivSimplex_surjective
    {A B : Type*} [Fintype A]
    (e : A ↪ B) :
    Function.Surjective (relabelUnivSimplex e) := by
  classical
  intro x
  refine ⟨stdSimplex.map (univMapSubtypeEquiv e).symm x, ?_⟩
  unfold relabelUnivSimplex
  rw [stdSimplex.map_comp_apply]
  have hcomp :
      (univMapSubtypeEquiv e) ∘
          (univMapSubtypeEquiv e).symm = id := by
    funext a
    exact (univMapSubtypeEquiv e).apply_symm_apply a
  rw [hcomp, stdSimplex.map_id_apply]
theorem relabelUnivSimplex_apply
    {A B : Type*} [Fintype A]
    [DecidableEq B]
    (e : A ↪ B)
    (x : stdSimplex ℝ {b // b ∈ (Finset.univ : Finset A).map e})
    (a : A) :
    relabelUnivSimplex e x a =
      extendFaceCoordinates ((Finset.univ : Finset A).map e) x (e a) := by
  classical
  let ea : {b // b ∈ (Finset.univ : Finset A).map e} :=
    ⟨e a, Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  rw [extendFaceCoordinates_of_mem _ _ ea.2]
  simp only [relabelUnivSimplex, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply]
  have hfilter :
      Finset.univ.filter
          (fun z : {b // b ∈ (Finset.univ : Finset A).map e} ↦
            univMapSubtypeEquiv e z = a) =
        {ea} := by
    have hea : univMapSubtypeEquiv e ea = a := by
      have heainv : (univMapSubtypeEquiv e).symm a = ea := by
        apply Subtype.ext
        rfl
      calc
        univMapSubtypeEquiv e ea =
            univMapSubtypeEquiv e ((univMapSubtypeEquiv e).symm a) :=
          congrArg (univMapSubtypeEquiv e) heainv.symm
        _ = a := (univMapSubtypeEquiv e).apply_symm_apply a
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hz
      apply (univMapSubtypeEquiv e).injective
      rw [hz, hea]
    · intro hz
      subst z
      exact hea
  rw [hfilter]
  simp [ea]
theorem stdSimplex_map_embedding_apply
    {A B : Type*} [Fintype A] [Fintype B]
    (e : A ↪ B) (x : stdSimplex ℝ A) (a : A) :
    stdSimplex.map e x (e a) = x a := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hfilter :
      Finset.univ.filter (fun q : A ↦ e q = e a) = {a} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact e.injective.eq_iff
  rw [hfilter]
  simp
theorem stdSimplex_map_embedding_apply_of_notMem_range
    {A B : Type*} [Fintype A] [Fintype B]
    (e : A ↪ B) (x : stdSimplex ℝ A) {b : B}
    (hb : b ∉ Set.range e) :
    stdSimplex.map e x b = 0 := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hfilter :
      Finset.univ.filter (fun q : A ↦ e q = b) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    exact fun hq ↦ hb ⟨q, hq⟩
  rw [hfilter]
  simp
def relabelFaceFamily
    {A B : Type*} [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A)) : Finset (Finset B) := by
  exact F.image fun t ↦ t.map e
end Moise
namespace TriangleFamily
variable {A B : Type*} [DecidableEq A] [DecidableEq B]
def faceOfRelabel (e : A ↪ B) {faces : Finset (Finset A)} :
    Face faces → Face (Moise.relabelFaceFamily e faces) :=
  fun f => ⟨f.1.map e, Finset.mem_image.mpr ⟨f.1, f.2, rfl⟩⟩
omit [DecidableEq A] in
theorem faceOfRelabel_val (e : A ↪ B) {faces : Finset (Finset A)}
    (f : Face faces) : (faceOfRelabel e f).1 = f.1.map e :=
  rfl
omit [DecidableEq A] in
theorem faceAdjacent_faceOfRelabel (e : A ↪ B) {faces : Finset (Finset A)}
    {f g : Face faces} (hfg : FaceAdjacent faces f g) :
    FaceAdjacent (Moise.relabelFaceFamily e faces)
      (faceOfRelabel e f) (faceOfRelabel e g) := by
  rcases hfg with ⟨edge, hedgeCard, hedgeLeft, hedgeRight⟩
  refine ⟨edge.map e, ?_, ?_, ?_⟩
  · simpa only [Finset.card_map] using hedgeCard
  · exact Finset.map_subset_map.mpr hedgeLeft
  · exact Finset.map_subset_map.mpr hedgeRight
omit [DecidableEq A] in
theorem reflTransGen_faceAdjacent_faceOfRelabel (e : A ↪ B)
    {faces : Finset (Finset A)} {f g : Face faces}
    (hfg : Relation.ReflTransGen (FaceAdjacent faces) f g) :
    Relation.ReflTransGen (FaceAdjacent (Moise.relabelFaceFamily e faces))
      (faceOfRelabel e f) (faceOfRelabel e g) := by
  induction hfg with
  | refl => exact Relation.ReflTransGen.refl
  | tail _hab hbc ih =>
      exact ih.tail (faceAdjacent_faceOfRelabel e hbc)
omit [DecidableEq A] in
theorem isDualConnected_relabel (e : A ↪ B) {faces : Finset (Finset A)}
    (hfaces : IsDualConnected faces) :
    IsDualConnected (Moise.relabelFaceFamily e faces) := by
  intro f g
  obtain ⟨f', hf', hfeq⟩ := Finset.mem_image.mp f.2
  obtain ⟨g', hg', hgeq⟩ := Finset.mem_image.mp g.2
  let fs : Face faces := ⟨f', hf'⟩
  let gs : Face faces := ⟨g', hg'⟩
  have hpath :=
    reflTransGen_faceAdjacent_faceOfRelabel e (hfaces fs gs)
  have hfval : (faceOfRelabel e fs).1 = f.1 := by
    change f'.map e = f.1
    exact hfeq
  have hgval : (faceOfRelabel e gs).1 = g.1 := by
    change g'.map e = g.1
    exact hgeq
  have hfs : faceOfRelabel e fs = f := Subtype.ext hfval
  have hgs : faceOfRelabel e gs = g := Subtype.ext hgval
  rw [hfs, hgs] at hpath
  exact hpath
omit [DecidableEq A] [DecidableEq B] in
theorem hasCrossEdge_relabel_of_mapped_edge_eq
    {C : Type*} [DecidableEq C]
    (eleft : A ↪ C) (eright : B ↪ C)
    {left : Finset (Finset A)} {right : Finset (Finset B)}
    (fleft : Face left) (fright : Face right)
    (edgeLeft : Finset A) (edgeRight : Finset B)
    (hedgeCard : edgeLeft.card = 2)
    (hedgeLeft : edgeLeft ⊆ fleft.1)
    (hedgeRight : edgeRight ⊆ fright.1)
    (hmap : edgeLeft.map eleft = edgeRight.map eright) :
    HasCrossEdge (Moise.relabelFaceFamily eleft left)
      (Moise.relabelFaceFamily eright right) := by
  refine
    ⟨faceOfRelabel eleft fleft, faceOfRelabel eright fright,
      edgeLeft.map eleft, ?_, ?_, ?_⟩
  · simpa only [Finset.card_map] using hedgeCard
  · exact Finset.map_subset_map.mpr hedgeLeft
  · rw [hmap]
    exact Finset.map_subset_map.mpr hedgeRight
theorem hasCrossEdge_relabel (e : A ↪ B)
    {left right : Finset (Finset A)} (hcross : HasCrossEdge left right) :
    HasCrossEdge (Moise.relabelFaceFamily e left)
      (Moise.relabelFaceFamily e right) := by
  rcases hcross with
    ⟨fleft, fright, edge, hedgeCard, hedgeLeft, hedgeRight⟩
  exact hasCrossEdge_relabel_of_mapped_edge_eq e e
    fleft fright edge edge hedgeCard hedgeLeft hedgeRight rfl
end TriangleFamily
namespace Moise
noncomputable def pushGeometricRealization
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A)) :
    GeometricRealization A F →
      GeometricRealization B (relabelFaceFamily e F) := by
  intro x
  refine ⟨stdSimplex.map e ⟨x.1, x.2.1⟩,
    (stdSimplex.map e ⟨x.1, x.2.1⟩).2, ?_⟩
  obtain ⟨t, ht, hxt⟩ := x.2.2
  refine ⟨t.map e, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
  intro b hb
  by_cases hbrange : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hbrange
    rw [stdSimplex_map_embedding_apply]
    apply hxt
    intro hat
    exact hb (Finset.mem_map.mpr ⟨a, hat, rfl⟩)
  · exact stdSimplex_map_embedding_apply_of_notMem_range e _ hbrange
noncomputable def pullGeometricRealization
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A)) :
    GeometricRealization B (relabelFaceFamily e F) →
      GeometricRealization A F := by
  intro y
  let u : Finset B := Classical.choose y.2.2
  have huData := Classical.choose_spec y.2.2
  have hu : u ∈ relabelFaceFamily e F := huData.1
  have hyu : ∀ b ∉ u, y.1 b = 0 := huData.2
  let t : Finset A := Classical.choose (Finset.mem_image.mp hu)
  have htData := Classical.choose_spec (Finset.mem_image.mp hu)
  have ht : t ∈ F := htData.1
  have hut : t.map e = u := htData.2
  have hyt : ∀ b ∉ t.map e, y.1 b = 0 := by
    intro b hb
    apply hyu b
    rwa [← hut]
  let x : A → ℝ := fun a ↦ y.1 (e a)
  have hx_nonneg : ∀ a, 0 ≤ x a := fun a ↦ y.2.1.1 (e a)
  have hx_sum : ∑ a, x a = 1 := by
    calc
      ∑ a, x a = ∑ a ∈ t, x a := by
        symm
        apply Finset.sum_subset (Finset.subset_univ t)
        intro a _ ha
        apply hyt (e a)
        intro hea
        obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hea
        exact ha (e.injective hba ▸ hb)
      _ = ∑ b ∈ t.map e, y.1 b := by
        rw [Finset.sum_map]
      _ = ∑ b, y.1 b := by
        apply Finset.sum_subset (Finset.subset_univ (t.map e))
        intro b _ hb
        exact hyt b hb
      _ = 1 := y.2.1.2
  refine ⟨x, ⟨hx_nonneg, hx_sum⟩, t, ht, ?_⟩
  intro a ha
  apply hyt (e a)
  intro hea
  obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hea
  exact ha (e.injective hba ▸ hb)
@[simp] theorem pushGeometricRealization_val
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A))
    (x : GeometricRealization A F) :
    (pushGeometricRealization e F x).1 =
      stdSimplex.map e ⟨x.1, x.2.1⟩ := rfl
@[simp] theorem pushGeometricRealization_apply_embedding
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A))
    (x : GeometricRealization A F) (a : A) :
    (pushGeometricRealization e F x).1 (e a) = x.1 a := by
  rw [pushGeometricRealization_val,
    stdSimplex_map_embedding_apply]
  rfl
theorem pushGeometricRealization_apply_of_notMem_range
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A))
    (x : GeometricRealization A F) {b : B}
    (hb : b ∉ Set.range e) :
    (pushGeometricRealization e F x).1 b = 0 := by
  rw [pushGeometricRealization_val]
  exact stdSimplex_map_embedding_apply_of_notMem_range e _ hb
theorem pushGeometricRealization_val_eq_of_val_eq
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F G : Finset (Finset A))
    (x : GeometricRealization A F)
    (y : GeometricRealization A G) (hxy : x.1 = y.1) :
    (pushGeometricRealization e F x).1 =
      (pushGeometricRealization e G y).1 := by
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    rw [pushGeometricRealization_apply_embedding,
      pushGeometricRealization_apply_embedding]
    exact congrFun hxy a
  · rw [pushGeometricRealization_apply_of_notMem_range e F x hb,
      pushGeometricRealization_apply_of_notMem_range e G y hb]
@[simp] theorem pullGeometricRealization_apply
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A))
    (y : GeometricRealization B (relabelFaceFamily e F)) (a : A) :
    (pullGeometricRealization e F y).1 a = y.1 (e a) := by
  rfl
@[simp] theorem pull_pushGeometricRealization
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A))
    (x : GeometricRealization A F) :
    pullGeometricRealization e F (pushGeometricRealization e F x) = x := by
  apply Subtype.ext
  funext a
  rw [pullGeometricRealization_apply, pushGeometricRealization_val]
  exact stdSimplex_map_embedding_apply e ⟨x.1, x.2.1⟩ a
@[simp] theorem push_pullGeometricRealization
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A))
    (y : GeometricRealization B (relabelFaceFamily e F)) :
    pushGeometricRealization e F (pullGeometricRealization e F y) = y := by
  apply Subtype.ext
  funext b
  by_cases hbrange : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hbrange
    rw [pushGeometricRealization_val]
    rw [stdSimplex_map_embedding_apply]
    exact pullGeometricRealization_apply e F y a
  · rw [pushGeometricRealization_val,
      stdSimplex_map_embedding_apply_of_notMem_range _ _ hbrange]
    obtain ⟨u, hu, hyu⟩ := y.2.2
    obtain ⟨t, -, hut⟩ := Finset.mem_image.mp hu
    symm
    apply hyu
    subst u
    intro hb
    obtain ⟨a, -, hab⟩ := Finset.mem_map.mp hb
    exact hbrange ⟨a, hab⟩
theorem continuous_pushGeometricRealization
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A)) :
    Continuous (pushGeometricRealization e F) := by
  apply Continuous.subtype_mk
  have hin :
      Continuous fun x : GeometricRealization A F ↦
        (⟨x.1, x.2.1⟩ : stdSimplex ℝ A) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  exact continuous_subtype_val.comp
    ((stdSimplex.continuous_map e).comp hin)
theorem continuous_pullGeometricRealization
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A)) :
    Continuous (pullGeometricRealization e F) := by
  apply Continuous.subtype_mk
  change Continuous fun y :
      GeometricRealization B (relabelFaceFamily e F) ↦
        fun a ↦ y.1 (e a)
  exact continuous_pi fun a ↦
    (continuous_apply (e a)).comp continuous_subtype_val
noncomputable def relabelGeometricRealizationHomeomorph
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B) (F : Finset (Finset A)) :
    GeometricRealization A F ≃ₜ
      GeometricRealization B (relabelFaceFamily e F) where
  toFun := pushGeometricRealization e F
  invFun := pullGeometricRealization e F
  left_inv := pull_pushGeometricRealization e F
  right_inv := push_pullGeometricRealization e F
  continuous_toFun := continuous_pushGeometricRealization e F
  continuous_invFun := continuous_pullGeometricRealization e F
theorem sum_extendFaceCoordinates_relabelUnivSimplex
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B]
    (e : A ↪ B)
    (x : stdSimplex ℝ
      {b // b ∈ (Finset.univ : Finset A).map e})
    (F : B → ℝ) :
    (∑ b : B,
        extendFaceCoordinates
          ((Finset.univ : Finset A).map e) x b * F b) =
      ∑ a : A, relabelUnivSimplex e x a * F (e a) := by
  classical
  calc
    (∑ b : B,
        extendFaceCoordinates
          ((Finset.univ : Finset A).map e) x b * F b) =
        ∑ b ∈ (Finset.univ : Finset A).map e,
          extendFaceCoordinates
            ((Finset.univ : Finset A).map e) x b * F b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      rw [extendFaceCoordinates_of_notMem _ _ hb, zero_mul]
    _ = ∑ a : A,
          extendFaceCoordinates
            ((Finset.univ : Finset A).map e) x (e a) *
              F (e a) := by
      rw [Finset.sum_map]
    _ = ∑ a : A, relabelUnivSimplex e x a * F (e a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [relabelUnivSimplex_apply]
theorem sum_attach_mul_eq_sum_extendFaceCoordinates
    {V : Type*} [DecidableEq V] (t : Finset V)
  (x : stdSimplex ℝ {v // v ∈ t}) (F : V → ℝ) :
    (∑ v : {v // v ∈ t}, x v * F v.1) =
      ∑ v ∈ t, extendFaceCoordinates t x v * F v := by
  rw [Finset.univ_eq_attach]
  calc
    (∑ v ∈ t.attach, x v * F v.1) =
        ∑ v ∈ t.attach, extendFaceCoordinates t x v.1 * F v.1 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [extendFaceCoordinates_of_mem t x v.2]
    _ = ∑ v ∈ t, extendFaceCoordinates t x v * F v :=
      Finset.sum_attach t fun v ↦ extendFaceCoordinates t x v * F v
theorem sum_extendFaceCoordinates_eq_of_eq
    {V : Type*} [DecidableEq V] {s t : Finset V}
    (x : stdSimplex ℝ {v // v ∈ s}) (y : stdSimplex ℝ {v // v ∈ t})
    (hxy : extendFaceCoordinates s x = extendFaceCoordinates t y)
    (F : V → ℝ) :
    (∑ v : {v // v ∈ s}, x v * F v.1) =
      ∑ v : {v // v ∈ t}, y v * F v.1 := by
  rw [sum_attach_mul_eq_sum_extendFaceCoordinates s x F,
    sum_attach_mul_eq_sum_extendFaceCoordinates t y F]
  calc
    (∑ v ∈ s, extendFaceCoordinates s x v * F v) =
        ∑ v ∈ s ∪ t, extendFaceCoordinates s x v * F v := by
      apply Finset.sum_subset Finset.subset_union_left
      intro v _ hv
      rw [extendFaceCoordinates_of_notMem s x hv, zero_mul]
    _ = ∑ v ∈ s ∪ t, extendFaceCoordinates t y v * F v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [congrFun hxy v]
    _ = ∑ v ∈ t, extendFaceCoordinates t y v * F v := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro v _ hv
      rw [extendFaceCoordinates_of_notMem t y hv, zero_mul]
structure LocallyFiniteTriangleComplex (S : Type*) [TopologicalSpace S] where
  Vertex : Type
  [vertexDecidableEq : DecidableEq Vertex]
  Face : Type
  [faceDecidableEq : DecidableEq Face]
  faceVertices : Face → Finset Vertex
  faceVertices_card : ∀ f, (faceVertices f).card = 3
  vertex_used : ∀ v, ∃ f, v ∈ faceVertices f
  faceMap : ∀ f, stdSimplex ℝ {v // v ∈ faceVertices f} → S
  faceMap_continuous : ∀ f, Continuous (faceMap f)
  faceMap_eq_iff : ∀ {f g} {x y},
    faceMap f x = faceMap g y ↔
      extendFaceCoordinates (faceVertices f) x =
        extendFaceCoordinates (faceVertices g) y
  locallyFinite : LocallyFinite fun f ↦ Set.range (faceMap f)
instance {S : Type*} [TopologicalSpace S] (T : LocallyFiniteTriangleComplex S) : DecidableEq T.Vertex := T.vertexDecidableEq
instance {S : Type*} [TopologicalSpace S] (T : LocallyFiniteTriangleComplex S) : DecidableEq T.Face := T.faceDecidableEq
namespace LocallyFiniteTriangleComplex
variable {S : Type*} [TopologicalSpace S] (K : LocallyFiniteTriangleComplex S)
def faceCarrier (f : K.Face) : Set S :=
  Set.range (K.faceMap f)
def support : Set S :=
  ⋃ f, K.faceCarrier f
theorem faceCarrier_nonempty (f : K.Face) : (K.faceCarrier f).Nonempty := by
  have hne : (K.faceVertices f).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := K.faceVertices_card f
    rw [h] at this
    simp at this
  let v : {v // v ∈ K.faceVertices f} := ⟨hne.choose, hne.choose_spec⟩
  exact ⟨K.faceMap f (stdSimplex.vertex v), Set.mem_range_self _⟩
theorem faceMap_injective (f : K.Face) : Function.Injective (K.faceMap f) := by
  intro x y hxy
  have hcoords := K.faceMap_eq_iff.mp hxy
  apply stdSimplex.ext
  funext v
  have hv := congrFun hcoords v.1
  simpa only [extendFaceCoordinates_of_mem (K.faceVertices f) x v.2,
    extendFaceCoordinates_of_mem (K.faceVertices f) y v.2] using hv
theorem isEmbedding_faceMap [T2Space S] (f : K.Face) :
    _root_.Topology.IsEmbedding (K.faceMap f) :=
  ((K.faceMap_continuous f).isClosedEmbedding (K.faceMap_injective f)).isEmbedding
theorem isCompact_faceCarrier (f : K.Face) : IsCompact (K.faceCarrier f) :=
  isCompact_range (K.faceMap_continuous f)
theorem isClosed_faceCarrier [T2Space S] (f : K.Face) : IsClosed (K.faceCarrier f) :=
  (K.isCompact_faceCarrier f).isClosed
theorem isClosed_support [T2Space S] : IsClosed K.support :=
  K.locallyFinite.isClosed_iUnion K.isClosed_faceCarrier
theorem extendFaceCoordinates_vertex (f : K.Face) {v : K.Vertex}
    (hv : v ∈ K.faceVertices f) :
    extendFaceCoordinates (K.faceVertices f)
        (stdSimplex.vertex ⟨v, hv⟩) = Pi.single v 1 := by
  funext w
  by_cases hwv : w = v
  · subst w
    simp [extendFaceCoordinates, hv]
  · by_cases hw : w ∈ K.faceVertices f
    · have hsub : (⟨w, hw⟩ : {w // w ∈ K.faceVertices f}) ≠ ⟨v, hv⟩ := by
        exact fun h ↦ hwv (congrArg Subtype.val h)
      simp [extendFaceCoordinates, hw, hwv, hsub]
    · simp [extendFaceCoordinates, hw, hwv]
noncomputable def incidentFace (v : K.Vertex) : K.Face :=
  Classical.choose (K.vertex_used v)
theorem mem_faceVertices_incidentFace (v : K.Vertex) :
    v ∈ K.faceVertices (K.incidentFace v) :=
  Classical.choose_spec (K.vertex_used v)
noncomputable def vertexPoint (v : K.Vertex) : S :=
  K.faceMap (K.incidentFace v)
    (stdSimplex.vertex ⟨v, K.mem_faceVertices_incidentFace v⟩)
theorem faceMap_vertex_eq_vertexPoint (f : K.Face) {v : K.Vertex}
    (hv : v ∈ K.faceVertices f) :
    K.faceMap f (stdSimplex.vertex ⟨v, hv⟩) = K.vertexPoint v := by
  apply K.faceMap_eq_iff.mpr
  rw [K.extendFaceCoordinates_vertex f hv,
    K.extendFaceCoordinates_vertex (K.incidentFace v)
      (K.mem_faceVertices_incidentFace v)]
theorem vertexPoint_in_faceCarrier (f : K.Face) {v : K.Vertex}
    (hv : v ∈ K.faceVertices f) : K.vertexPoint v ∈ K.faceCarrier f :=
  ⟨stdSimplex.vertex ⟨v, hv⟩, K.faceMap_vertex_eq_vertexPoint f hv⟩
theorem vertexPoint_injective : Function.Injective K.vertexPoint := by
  intro v w hvw
  have hcoords := K.faceMap_eq_iff.mp hvw
  rw [K.extendFaceCoordinates_vertex (K.incidentFace v)
      (K.mem_faceVertices_incidentFace v),
    K.extendFaceCoordinates_vertex (K.incidentFace w)
      (K.mem_faceVertices_incidentFace w)] at hcoords
  by_contra hvw'
  have h := congrFun hcoords v
  simp [hvw'] at h
theorem locallyFinite_vertexPoints :
    LocallyFinite fun v : K.Vertex ↦ ({K.vertexPoint v} : Set S) := by
  intro x
  obtain ⟨U, hUx, hfinite⟩ := K.locallyFinite x
  refine ⟨U, hUx, ?_⟩
  let F : Set K.Face := {f | (K.faceCarrier f ∩ U).Nonempty}
  let V : Set K.Vertex := ⋃ f ∈ F, (K.faceVertices f : Set K.Vertex)
  have hVfinite : V.Finite := hfinite.biUnion fun f _ ↦
    (K.faceVertices f).finite_toSet
  apply hVfinite.subset
  intro v hv
  obtain ⟨p, hpv, hpU⟩ := hv
  have hp : p = K.vertexPoint v := hpv
  subst p
  apply Set.mem_iUnion₂.mpr
  refine ⟨K.incidentFace v, ?_, K.mem_faceVertices_incidentFace v⟩
  exact ⟨K.vertexPoint v,
    K.vertexPoint_in_faceCarrier (K.incidentFace v)
      (K.mem_faceVertices_incidentFace v), hpU⟩
noncomputable def faceVertexEquiv (f : K.Face) : Fin 3 ≃ {v // v ∈ K.faceVertices f} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, K.faceVertices_card f])
noncomputable def faceVertex (f : K.Face) (i : ZMod 3) : K.Vertex :=
  (K.faceVertexEquiv f ((ZMod.finEquiv 3).symm i)).1
theorem faceVertex_mem (f : K.Face) (i : ZMod 3) :
    K.faceVertex f i ∈ K.faceVertices f :=
  (K.faceVertexEquiv f ((ZMod.finEquiv 3).symm i)).2
theorem faceVertex_injective (f : K.Face) : Function.Injective (K.faceVertex f) := by
  intro i j hij
  apply (ZMod.finEquiv 3).symm.injective
  apply (K.faceVertexEquiv f).injective
  exact Subtype.ext hij
theorem faceVertex_ne_next (f : K.Face) (i : ZMod 3) :
    K.faceVertex f i ≠ K.faceVertex f (i + 1) := by
  intro h
  have hi : i = i + 1 := K.faceVertex_injective f h
  have hone : (0 : ZMod 3) = 1 := by
    calc
      0 = i - i := by abel
      _ = (i + 1) - i := congrArg (fun z ↦ z - i) hi
      _ = 1 := by abel
  exact (by decide : (0 : ZMod 3) ≠ 1) hone
theorem faceVertex_ne_add_two (f : K.Face) (i : ZMod 3) :
    K.faceVertex f i ≠ K.faceVertex f (i + 2) := by
  intro h
  have hi : i = i + 2 := K.faceVertex_injective f h
  have htwo : (0 : ZMod 3) = 2 := by
    calc
      0 = i - i := by abel
      _ = (i + 2) - i := congrArg (fun z ↦ z - i) hi
      _ = 2 := by abel
  exact (by decide : (0 : ZMod 3) ≠ 2) htwo
def IsEdge (e : Finset K.Vertex) : Prop :=
  e.card = 2 ∧ ∃ f : K.Face, e ⊆ K.faceVertices f
abbrev Edge := {e : Finset K.Vertex // K.IsEdge e}
noncomputable def edgeFirst (e : K.Edge) : K.Vertex :=
  (Finset.card_eq_two.mp e.2.1).choose
noncomputable def edgeSecond (e : K.Edge) : K.Vertex :=
  (Finset.card_eq_two.mp e.2.1).choose_spec.choose
theorem edgeFirst_ne_edgeSecond (e : K.Edge) :
    K.edgeFirst e ≠ K.edgeSecond e :=
  (Finset.card_eq_two.mp e.2.1).choose_spec.choose_spec.1
theorem edge_eq_pair (e : K.Edge) :
    e.1 = {K.edgeFirst e, K.edgeSecond e} :=
  (Finset.card_eq_two.mp e.2.1).choose_spec.choose_spec.2
theorem edgeFirst_mem (e : K.Edge) : K.edgeFirst e ∈ e.1 := by
  rw [K.edge_eq_pair e]
  simp
theorem edgeSecond_mem (e : K.Edge) : K.edgeSecond e ∈ e.1 := by
  rw [K.edge_eq_pair e]
  simp
noncomputable def faceEdge (f : K.Face) (i : ZMod 3) : K.Edge := by
  refine ⟨{K.faceVertex f i, K.faceVertex f (i + 1)}, ?_⟩
  refine ⟨?_, f, ?_⟩
  · simp [K.faceVertex_ne_next f i]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact K.faceVertex_mem f i
    · exact K.faceVertex_mem f (i + 1)
@[simp] theorem faceEdge_val (f : K.Face) (i : ZMod 3) :
    (K.faceEdge f i).1 = {K.faceVertex f i, K.faceVertex f (i + 1)} := rfl
theorem faceEdge_inter_next (f : K.Face) (i : ZMod 3) :
    (K.faceEdge f i).1 ∩ (K.faceEdge f (i + 1)).1 =
      {K.faceVertex f (i + 1)} := by
  ext v
  simp only [faceEdge_val, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton, add_assoc, one_add_one_eq_two]
  constructor
  · rintro ⟨hvi | hvi, hvnext | hvtwo⟩
    · exact (K.faceVertex_ne_next f i (hvi.symm.trans hvnext)).elim
    · exact (K.faceVertex_ne_add_two f i (hvi.symm.trans hvtwo)).elim
    · exact hvi
    · exact hvi
  · intro hv
    exact ⟨Or.inr hv, Or.inl hv⟩
theorem faceEdge_ne_next (f : K.Face) (i : ZMod 3) :
    K.faceEdge f i ≠ K.faceEdge f (i + 1) := by
  intro h
  have hval := congrArg (fun e : K.Edge ↦ e.1) h
  have hmem : K.faceVertex f i ∈ (K.faceEdge f (i + 1)).1 := by
    rw [← hval]
    simp
  simp only [faceEdge_val, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hi | hi
  · exact K.faceVertex_ne_next f i hi
  · have hz : i = i + 2 := K.faceVertex_injective f (by
        simpa only [one_add_one_eq_two, add_assoc] using hi)
    have htwo : (0 : ZMod 3) = 2 := by
      calc
        0 = i - i := by abel
        _ = (i + 2) - i := congrArg (fun z ↦ z - i) hz
        _ = 2 := by abel
    exact (by decide : (0 : ZMod 3) ≠ 2) htwo
theorem faceEdge_endpoint_order (f : K.Face) (i : ZMod 3) :
    (K.edgeFirst (K.faceEdge f i) = K.faceVertex f i ∧
        K.edgeSecond (K.faceEdge f i) = K.faceVertex f (i + 1)) ∨
      (K.edgeFirst (K.faceEdge f i) = K.faceVertex f (i + 1) ∧
        K.edgeSecond (K.faceEdge f i) = K.faceVertex f i) := by
  have hfirst := K.edgeFirst_mem (K.faceEdge f i)
  have hsecond := K.edgeSecond_mem (K.faceEdge f i)
  rw [K.faceEdge_val f i] at hfirst hsecond
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfirst hsecond
  rcases hfirst with hfirst | hfirst <;> rcases hsecond with hsecond | hsecond
  · exact (K.edgeFirst_ne_edgeSecond (K.faceEdge f i)
      (hfirst.trans hsecond.symm)).elim
  · exact Or.inl ⟨hfirst, hsecond⟩
  · exact Or.inr ⟨hfirst, hsecond⟩
  · exact (K.edgeFirst_ne_edgeSecond (K.faceEdge f i)
      (hfirst.trans hsecond.symm)).elim
noncomputable def edgeSimplexPath (e : K.Edge) (r : Set.Icc (0 : ℝ) 1) :
    stdSimplex ℝ {v // v ∈ e.1} := by
  let a : {v // v ∈ e.1} := ⟨K.edgeFirst e, K.edgeFirst_mem e⟩
  let b : {v // v ∈ e.1} := ⟨K.edgeSecond e, K.edgeSecond_mem e⟩
  let x := AffineMap.lineMap (stdSimplex.vertex a : {v // v ∈ e.1} → ℝ)
    (stdSimplex.vertex b : {v // v ∈ e.1} → ℝ) r.1
  exact ⟨x, (convex_stdSimplex ℝ {v // v ∈ e.1}).lineMap_mem
    (stdSimplex.vertex a).2 (stdSimplex.vertex b).2 r.2⟩
theorem continuous_edgeSimplexPath (e : K.Edge) :
    Continuous (K.edgeSimplexPath e) := by
  apply Continuous.subtype_mk
  exact (AffineMap.lineMap (k := ℝ)
    (stdSimplex.vertex
      (⟨K.edgeFirst e, K.edgeFirst_mem e⟩ : {v // v ∈ e.1}) :
        {v // v ∈ e.1} → ℝ)
    (stdSimplex.vertex
      (⟨K.edgeSecond e, K.edgeSecond_mem e⟩ : {v // v ∈ e.1}) :
        {v // v ∈ e.1} → ℝ)).continuous_of_finiteDimensional.comp continuous_subtype_val
@[simp] theorem edgeSimplexPath_apply_first (e : K.Edge)
    (r : Set.Icc (0 : ℝ) 1) :
    K.edgeSimplexPath e r ⟨K.edgeFirst e, K.edgeFirst_mem e⟩ = 1 - r.1 := by
  let a : {v // v ∈ e.1} := ⟨K.edgeFirst e, K.edgeFirst_mem e⟩
  let b : {v // v ∈ e.1} := ⟨K.edgeSecond e, K.edgeSecond_mem e⟩
  have hab : a ≠ b := by
    intro h
    exact K.edgeFirst_ne_edgeSecond e (congrArg Subtype.val h)
  change (K.edgeSimplexPath e r).1 a = 1 - r.1
  dsimp only [edgeSimplexPath]
  rw [AffineMap.lineMap_apply_module]
  dsimp only [a, b] at hab ⊢
  simp [hab]
@[simp] theorem edgeSimplexPath_apply_second (e : K.Edge)
    (r : Set.Icc (0 : ℝ) 1) :
    K.edgeSimplexPath e r ⟨K.edgeSecond e, K.edgeSecond_mem e⟩ = r.1 := by
  let a : {v // v ∈ e.1} := ⟨K.edgeFirst e, K.edgeFirst_mem e⟩
  let b : {v // v ∈ e.1} := ⟨K.edgeSecond e, K.edgeSecond_mem e⟩
  have hab : a ≠ b := by
    intro h
    exact K.edgeFirst_ne_edgeSecond e (congrArg Subtype.val h)
  change (K.edgeSimplexPath e r).1 b = r.1
  dsimp only [edgeSimplexPath]
  rw [AffineMap.lineMap_apply_module]
  dsimp only [a, b] at hab ⊢
  simp [hab]
theorem edgeSimplexPath_injective (e : K.Edge) :
    Function.Injective (K.edgeSimplexPath e) := by
  intro r s hrs
  apply Subtype.ext
  have hcoord := congrArg
    (fun x : stdSimplex ℝ {v // v ∈ e.1} =>
      x ⟨K.edgeSecond e, K.edgeSecond_mem e⟩) hrs
  simpa using hcoord
noncomputable def edgeFace (e : K.Edge) : K.Face :=
  Classical.choose e.2.2
theorem edge_subset_faceVertices (e : K.Edge) :
    e.1 ⊆ K.faceVertices (K.edgeFace e) :=
  Classical.choose_spec e.2.2
def edgeVertexToFace (e : K.Edge) :
    {v // v ∈ e.1} → {v // v ∈ K.faceVertices (K.edgeFace e)} :=
  fun v ↦ ⟨v.1, K.edge_subset_faceVertices e v.2⟩
theorem extendFaceCoordinates_map_edgeVertexToFace (e : K.Edge)
    (x : stdSimplex ℝ {v // v ∈ e.1}) :
    extendFaceCoordinates (K.faceVertices (K.edgeFace e))
        (stdSimplex.map (K.edgeVertexToFace e) x) =
      extendFaceCoordinates e.1 x := by
  unfold edgeVertexToFace
  exact extendFaceCoordinates_map_subset (K.edge_subset_faceVertices e) x
noncomputable def edgeMap (e : K.Edge) (x : stdSimplex ℝ {v // v ∈ e.1}) : S :=
  K.faceMap (K.edgeFace e) (stdSimplex.map (K.edgeVertexToFace e) x)
noncomputable def edgePath (e : K.Edge) (r : Set.Icc (0 : ℝ) 1) : S :=
  K.edgeMap e (K.edgeSimplexPath e r)
theorem edgeMap_eq_faceMap (e : K.Edge) (f : K.Face)
    (hef : e.1 ⊆ K.faceVertices f) (x : stdSimplex ℝ {v // v ∈ e.1}) :
    K.edgeMap e x = K.faceMap f
      (stdSimplex.map (fun v : {v // v ∈ e.1} ↦ ⟨v.1, hef v.2⟩) x) := by
  apply K.faceMap_eq_iff.mpr
  calc
    extendFaceCoordinates (K.faceVertices (K.edgeFace e))
        (stdSimplex.map (K.edgeVertexToFace e) x) =
        extendFaceCoordinates e.1 x := by
          exact K.extendFaceCoordinates_map_edgeVertexToFace e x
    _ = extendFaceCoordinates (K.faceVertices f)
        (stdSimplex.map (fun v : {v // v ∈ e.1} ↦ ⟨v.1, hef v.2⟩) x) :=
      (extendFaceCoordinates_map_subset hef x).symm
theorem continuous_edgeMap (e : K.Edge) : Continuous (K.edgeMap e) :=
  (K.faceMap_continuous (K.edgeFace e)).comp
    (stdSimplex.continuous_map (K.edgeVertexToFace e))
theorem continuous_edgePath (e : K.Edge) : Continuous (K.edgePath e) :=
  (K.continuous_edgeMap e).comp (K.continuous_edgeSimplexPath e)
theorem edgeMap_injective (e : K.Edge) : Function.Injective (K.edgeMap e) := by
  intro x y hxy
  have hcoords := K.faceMap_eq_iff.mp hxy
  have hcoords' : extendFaceCoordinates e.1 x = extendFaceCoordinates e.1 y := by
    calc
      extendFaceCoordinates e.1 x =
          extendFaceCoordinates (K.faceVertices (K.edgeFace e))
            (stdSimplex.map (K.edgeVertexToFace e) x) := by
        exact (K.extendFaceCoordinates_map_edgeVertexToFace e x).symm
      _ = extendFaceCoordinates (K.faceVertices (K.edgeFace e))
            (stdSimplex.map (K.edgeVertexToFace e) y) := hcoords
      _ = extendFaceCoordinates e.1 y := by
        exact K.extendFaceCoordinates_map_edgeVertexToFace e y
  apply stdSimplex.ext
  funext v
  have h := congrFun hcoords' v.1
  simpa only [extendFaceCoordinates_of_mem e.1 x v.2,
    extendFaceCoordinates_of_mem e.1 y v.2] using h
theorem edgePath_injective (e : K.Edge) : Function.Injective (K.edgePath e) :=
  (K.edgeMap_injective e).comp (K.edgeSimplexPath_injective e)
theorem range_edgeSimplexPath (e : K.Edge) :
    Set.range (K.edgeSimplexPath e) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let r : Set.Icc (0 : ℝ) 1 :=
    ⟨x ⟨K.edgeSecond e, K.edgeSecond_mem e⟩,
      mem_Icc_of_mem_stdSimplex x.2 ⟨K.edgeSecond e, K.edgeSecond_mem e⟩⟩
  refine ⟨r, ?_⟩
  apply stdSimplex.ext
  funext v
  by_cases hvFirst : v.1 = K.edgeFirst e
  · have hv : v = ⟨K.edgeFirst e, K.edgeFirst_mem e⟩ := Subtype.ext hvFirst
    subst v
    rw [K.edgeSimplexPath_apply_first]
    have hsumPair :
        x ⟨K.edgeFirst e, K.edgeFirst_mem e⟩ +
            x ⟨K.edgeSecond e, K.edgeSecond_mem e⟩ = 1 := by
      let a : {v // v ∈ e.1} := ⟨K.edgeFirst e, K.edgeFirst_mem e⟩
      let b : {v // v ∈ e.1} := ⟨K.edgeSecond e, K.edgeSecond_mem e⟩
      have hab : a ≠ b := by
        intro h
        exact K.edgeFirst_ne_edgeSecond e (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset {v // v ∈ e.1}) = {a, b} := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hw : w.1 = K.edgeFirst e ∨ w.1 = K.edgeSecond e := by
          simpa only [K.edge_eq_pair e, Finset.mem_insert, Finset.mem_singleton] using w.2
        rcases hw with hw | hw
        · exact Or.inl (Subtype.ext hw)
        · exact Or.inr (Subtype.ext hw)
      calc
        x ⟨K.edgeFirst e, K.edgeFirst_mem e⟩ +
            x ⟨K.edgeSecond e, K.edgeSecond_mem e⟩ =
            ∑ w : {w // w ∈ e.1}, x w := by
              change x a + x b =
                (Finset.univ : Finset {v // v ∈ e.1}).sum (fun w => x w)
              rw [huniv]
              simp [hab]
        _ = 1 := x.2.2
    change 1 - x ⟨K.edgeSecond e, K.edgeSecond_mem e⟩ =
      x ⟨K.edgeFirst e, K.edgeFirst_mem e⟩
    linarith
  · have hvSecond : v.1 = K.edgeSecond e := by
      have hv : v.1 = K.edgeFirst e ∨ v.1 = K.edgeSecond e := by
        simpa only [K.edge_eq_pair e, Finset.mem_insert, Finset.mem_singleton] using v.2
      exact hv.resolve_left hvFirst
    have hv : v = ⟨K.edgeSecond e, K.edgeSecond_mem e⟩ := Subtype.ext hvSecond
    subst v
    rw [K.edgeSimplexPath_apply_second]
def edgeCarrier (e : K.Edge) : Set S :=
  Set.range (K.edgeMap e)
theorem range_edgePath (e : K.Edge) :
    Set.range (K.edgePath e) = K.edgeCarrier e := by
  apply Set.Subset.antisymm
  · rintro y ⟨r, rfl⟩
    exact ⟨K.edgeSimplexPath e r, rfl⟩
  · rintro y ⟨x, rfl⟩
    have hx : x ∈ Set.range (K.edgeSimplexPath e) := by
      rw [K.range_edgeSimplexPath e]
      exact Set.mem_univ x
    obtain ⟨r, rfl⟩ := hx
    exact ⟨r, rfl⟩
theorem edgeMap_vertex_eq_vertexPoint (e : K.Edge) (v : {v // v ∈ e.1}) :
    K.edgeMap e (stdSimplex.vertex v) = K.vertexPoint v.1 := by
  rw [edgeMap, stdSimplex.map_vertex]
  exact K.faceMap_vertex_eq_vertexPoint (K.edgeFace e)
    (K.edge_subset_faceVertices e v.2)
theorem edgeCarrier_inter_subset_sharedVertices {e d : K.Edge} (hed : e ≠ d) :
    K.edgeCarrier e ∩ K.edgeCarrier d ⊆
      {p | ∃ v : K.Vertex, v ∈ e.1 ∧ v ∈ d.1 ∧ p = K.vertexPoint v} := by
  rintro p ⟨⟨x, hxp⟩, ⟨y, hyp⟩⟩
  have hcoords₀ := K.faceMap_eq_iff.mp (hxp.trans hyp.symm)
  have hcoords : extendFaceCoordinates e.1 x = extendFaceCoordinates d.1 y := by
    calc
      extendFaceCoordinates e.1 x =
          extendFaceCoordinates (K.faceVertices (K.edgeFace e))
            (stdSimplex.map (K.edgeVertexToFace e) x) :=
        (K.extendFaceCoordinates_map_edgeVertexToFace e x).symm
      _ = extendFaceCoordinates (K.faceVertices (K.edgeFace d))
            (stdSimplex.map (K.edgeVertexToFace d) y) := hcoords₀
      _ = extendFaceCoordinates d.1 y :=
        K.extendFaceCoordinates_map_edgeVertexToFace d y
  have hex : ∃ v : {v // v ∈ e.1}, 0 < x v := by
    by_contra h
    push Not at h
    have hxzero : ∀ v : {v // v ∈ e.1}, x v = 0 := by
      intro v
      exact le_antisymm (h v) (x.2.1 v)
    have hsum : ∑ v, x v = 0 := by simp [hxzero]
    have hone : (1 : ℝ) = 0 := x.2.2.symm.trans hsum
    norm_num at hone
  obtain ⟨v, hvpos⟩ := hex
  have hvd : v.1 ∈ d.1 := by
    by_contra hvd
    have hc := congrFun hcoords v.1
    rw [extendFaceCoordinates_of_mem e.1 x v.2,
      extendFaceCoordinates_of_notMem d.1 y hvd] at hc
    linarith
  have hxzero : ∀ w : {w // w ∈ e.1}, w ≠ v → x w = 0 := by
    intro w hwv
    by_contra hxw
    have hxwpos : 0 < x w := lt_of_le_of_ne (x.2.1 w) (Ne.symm hxw)
    have hwd : w.1 ∈ d.1 := by
      by_contra hwd
      have hc := congrFun hcoords w.1
      rw [extendFaceCoordinates_of_mem e.1 x w.2,
        extendFaceCoordinates_of_notMem d.1 y hwd] at hc
      linarith
    have hvw : v.1 ≠ w.1 := by
      intro h
      exact hwv (Subtype.ext h.symm)
    let q : Finset K.Vertex := {v.1, w.1}
    have hqcard : q.card = 2 := by simp [q, hvw]
    have hqe : q ⊆ e.1 := by
      intro z hz
      simp only [q, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact v.2
      · exact w.2
    have hqd : q ⊆ d.1 := by
      intro z hz
      simp only [q, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvd
      · exact hwd
    have hqeEq : q = e.1 :=
      Finset.eq_of_subset_of_card_le hqe (by rw [hqcard, e.2.1])
    have hqdEq : q = d.1 :=
      Finset.eq_of_subset_of_card_le hqd (by rw [hqcard, d.2.1])
    apply hed
    apply Subtype.ext
    exact hqeEq.symm.trans hqdEq
  have hxv : x v = 1 := by
    calc
      x v = ∑ w, x w := by
        rw [Finset.sum_eq_single v]
        · intro w _ hw
          exact hxzero w hw
        · simp
      _ = 1 := x.2.2
  have hxvertex : x = stdSimplex.vertex v := by
    apply stdSimplex.ext
    funext w
    by_cases hwv : w = v
    · subst w
      simp [hxv]
    · rw [hxzero w hwv]
      simp [hwv]
  refine ⟨v.1, v.2, hvd, ?_⟩
  rw [← hxp, hxvertex]
  exact K.edgeMap_vertex_eq_vertexPoint e v
theorem edgeCarrier_inter_eq_sharedVertices {e d : K.Edge} (hed : e ≠ d) :
    K.edgeCarrier e ∩ K.edgeCarrier d =
      {p | ∃ v : K.Vertex, v ∈ e.1 ∧ v ∈ d.1 ∧ p = K.vertexPoint v} := by
  apply Set.Subset.antisymm (K.edgeCarrier_inter_subset_sharedVertices hed)
  rintro p ⟨v, hve, hvd, rfl⟩
  let ve : {w // w ∈ e.1} := ⟨v, hve⟩
  let vd : {w // w ∈ d.1} := ⟨v, hvd⟩
  exact ⟨⟨stdSimplex.vertex ve, K.edgeMap_vertex_eq_vertexPoint e ve⟩,
    ⟨stdSimplex.vertex vd, K.edgeMap_vertex_eq_vertexPoint d vd⟩⟩
theorem isCompact_edgeCarrier (e : K.Edge) : IsCompact (K.edgeCarrier e) :=
  isCompact_range (K.continuous_edgeMap e)
theorem edgeCarrier_subset_faceCarrier (e : K.Edge) :
    K.edgeCarrier e ⊆ K.faceCarrier (K.edgeFace e) := by
  rintro y ⟨x, rfl⟩
  exact ⟨stdSimplex.map (K.edgeVertexToFace e) x, rfl⟩
theorem locallyFinite_edgeCarriers : LocallyFinite K.edgeCarrier := by
  intro x
  obtain ⟨U, hUx, hfinite⟩ := K.locallyFinite x
  refine ⟨U, hUx, ?_⟩
  let F : Set K.Face := {f | (K.faceCarrier f ∩ U).Nonempty}
  let E : Set K.Edge := ⋃ f ∈ F,
    {e : K.Edge | e.1 ∈ (K.faceVertices f).powersetCard 2}
  have hfiber (f : K.Face) :
      ({e : K.Edge | e.1 ∈ (K.faceVertices f).powersetCard 2} : Set K.Edge).Finite := by
    change ((fun e : K.Edge ↦ e.1) ⁻¹'
      ((K.faceVertices f).powersetCard 2 : Set (Finset K.Vertex))).Finite
    exact Set.Finite.preimage Subtype.val_injective.injOn
      ((K.faceVertices f).powersetCard 2).finite_toSet
  have hEfinite : E.Finite := hfinite.biUnion fun f _ ↦ hfiber f
  apply hEfinite.subset
  intro e he
  obtain ⟨p, hpEdge, hpU⟩ := he
  apply Set.mem_iUnion₂.mpr
  refine ⟨K.edgeFace e, ?_, ?_⟩
  · exact ⟨p, K.edgeCarrier_subset_faceCarrier e hpEdge, hpU⟩
  · exact Finset.mem_powersetCard.mpr
      ⟨K.edge_subset_faceVertices e, e.2.1⟩
theorem edgeSimplexPath_zero (e : K.Edge) :
    K.edgeSimplexPath e ⟨0, by simp⟩ =
      stdSimplex.vertex ⟨K.edgeFirst e, K.edgeFirst_mem e⟩ := by
  apply stdSimplex.ext
  let a : {v // v ∈ e.1} := ⟨K.edgeFirst e, K.edgeFirst_mem e⟩
  let b : {v // v ∈ e.1} := ⟨K.edgeSecond e, K.edgeSecond_mem e⟩
  change AffineMap.lineMap (stdSimplex.vertex a : {v // v ∈ e.1} → ℝ)
    (stdSimplex.vertex b : {v // v ∈ e.1} → ℝ) 0 = stdSimplex.vertex a
  simp [AffineMap.lineMap_apply_module]
theorem edgeSimplexPath_one (e : K.Edge) :
    K.edgeSimplexPath e ⟨1, by simp⟩ =
      stdSimplex.vertex ⟨K.edgeSecond e, K.edgeSecond_mem e⟩ := by
  apply stdSimplex.ext
  let a : {v // v ∈ e.1} := ⟨K.edgeFirst e, K.edgeFirst_mem e⟩
  let b : {v // v ∈ e.1} := ⟨K.edgeSecond e, K.edgeSecond_mem e⟩
  change AffineMap.lineMap (stdSimplex.vertex a : {v // v ∈ e.1} → ℝ)
    (stdSimplex.vertex b : {v // v ∈ e.1} → ℝ) 1 = stdSimplex.vertex b
  simp [AffineMap.lineMap_apply_module]
theorem edgePath_zero (e : K.Edge) :
    K.edgePath e ⟨0, by simp⟩ = K.vertexPoint (K.edgeFirst e) := by
  rw [edgePath, K.edgeSimplexPath_zero e,
    K.edgeMap_vertex_eq_vertexPoint e]
theorem edgePath_one (e : K.Edge) :
    K.edgePath e ⟨1, by simp⟩ = K.vertexPoint (K.edgeSecond e) := by
  rw [edgePath, K.edgeSimplexPath_one e,
    K.edgeMap_vertex_eq_vertexPoint e]
abbrev oneSkeleton : Set S :=
  ⋃ e : K.Edge, K.edgeCarrier e
theorem edgeCarrier_subset_oneSkeleton (e : K.Edge) :
    K.edgeCarrier e ⊆ K.oneSkeleton :=
  Set.subset_iUnion (fun d : K.Edge ↦ K.edgeCarrier d) e
theorem locallyFinite_oneSkeleton_cover : LocallyFinite K.edgeCarrier :=
  K.locallyFinite_edgeCarriers
noncomputable def edgeParameter (e : K.Edge) (p : S) (hp : p ∈ K.edgeCarrier e) :
    Set.Icc (0 : ℝ) 1 :=
  Classical.choose (by rw [← K.range_edgePath e] at hp; exact hp)
theorem edgePath_edgeParameter (e : K.Edge) (p : S) (hp : p ∈ K.edgeCarrier e) :
    K.edgePath e (K.edgeParameter e p hp) = p :=
  Classical.choose_spec (by rw [← K.range_edgePath e] at hp; exact hp)
theorem edgeParameter_unique (e : K.Edge) (p : S) (hp : p ∈ K.edgeCarrier e)
    (r : Set.Icc (0 : ℝ) 1) (hr : K.edgePath e r = p) :
    K.edgeParameter e p hp = r := by
  apply K.edgePath_injective e
  rw [K.edgePath_edgeParameter e p hp, hr]
theorem vertexPoint_mem_edgeCarrier_iff (v : K.Vertex) (e : K.Edge) :
    K.vertexPoint v ∈ K.edgeCarrier e ↔ v ∈ e.1 := by
  constructor
  · rintro ⟨x, hx⟩
    have hcoords := K.faceMap_eq_iff.mp hx.symm
    rw [K.extendFaceCoordinates_map_edgeVertexToFace e x,
      K.extendFaceCoordinates_vertex (K.incidentFace v)
        (K.mem_faceVertices_incidentFace v)] at hcoords
    by_contra hve
    have h := congrFun hcoords v
    simp [extendFaceCoordinates, hve] at h
  · intro hve
    let w : {w // w ∈ e.1} := ⟨v, hve⟩
    exact ⟨stdSimplex.vertex w, K.edgeMap_vertex_eq_vertexPoint e w⟩
@[simp] theorem edgeParameter_vertexPoint_first (e : K.Edge) :
    K.edgeParameter e (K.vertexPoint (K.edgeFirst e))
      ((K.vertexPoint_mem_edgeCarrier_iff (K.edgeFirst e) e).mpr (K.edgeFirst_mem e)) =
        ⟨0, by simp⟩ := by
  apply K.edgeParameter_unique
  exact K.edgePath_zero e
@[simp] theorem edgeParameter_vertexPoint_second (e : K.Edge) :
    K.edgeParameter e (K.vertexPoint (K.edgeSecond e))
      ((K.vertexPoint_mem_edgeCarrier_iff (K.edgeSecond e) e).mpr (K.edgeSecond_mem e)) =
        ⟨1, by simp⟩ := by
  apply K.edgeParameter_unique
  exact K.edgePath_one e
theorem disjoint_vertexPoint_edgeCarrier {v : K.Vertex} {e : K.Edge}
    (hve : v ∉ e.1) : Disjoint ({K.vertexPoint v} : Set S) (K.edgeCarrier e) := by
  rw [Set.disjoint_singleton_left]
  exact fun h ↦ hve ((K.vertexPoint_mem_edgeCarrier_iff v e).mp h)
theorem isClosed_edgeCarrier [T2Space S] (e : K.Edge) : IsClosed (K.edgeCarrier e) :=
  (K.isCompact_edgeCarrier e).isClosed
noncomputable def edgePathToCarrier (e : K.Edge) :
    Set.Icc (0 : ℝ) 1 → K.edgeCarrier e :=
  fun r ↦ ⟨K.edgePath e r, by rw [← K.range_edgePath e]; exact Set.mem_range_self r⟩
theorem continuous_edgePathToCarrier (e : K.Edge) :
    Continuous (K.edgePathToCarrier e) := by
  apply Continuous.subtype_mk
  exact K.continuous_edgePath e
theorem edgePathToCarrier_injective (e : K.Edge) :
    Function.Injective (K.edgePathToCarrier e) := by
  intro r s hrs
  apply K.edgePath_injective e
  exact congrArg Subtype.val hrs
theorem edgePathToCarrier_surjective (e : K.Edge) :
    Function.Surjective (K.edgePathToCarrier e) := by
  rintro ⟨p, hp⟩
  rw [← K.range_edgePath e] at hp
  obtain ⟨r, rfl⟩ := hp
  exact ⟨r, rfl⟩
noncomputable def edgePathHomeomorph [T2Space S] (e : K.Edge) :
    Set.Icc (0 : ℝ) 1 ≃ₜ K.edgeCarrier e :=
  ((K.continuous_edgePathToCarrier e).isClosedEmbedding
    (K.edgePathToCarrier_injective e)).isEmbedding.toHomeomorphOfSurjective
      (K.edgePathToCarrier_surjective e)
@[simp] theorem edgePathHomeomorph_apply [T2Space S] (e : K.Edge)
    (r : Set.Icc (0 : ℝ) 1) :
    (K.edgePathHomeomorph e r).1 = K.edgePath e r := rfl
theorem edgePathHomeomorph_symm_val [T2Space S] (e : K.Edge)
    (p : K.edgeCarrier e) :
    K.edgePath e ((K.edgePathHomeomorph e).symm p) = p.1 := by
  exact congrArg Subtype.val ((K.edgePathHomeomorph e).apply_symm_apply p)
theorem isClosed_iUnion_edgeCarrier_notMem [T2Space S] (v : K.Vertex) :
    IsClosed (⋃ e : {e : K.Edge // v ∉ e.1}, K.edgeCarrier e.1) := by
  apply (K.locallyFinite_edgeCarriers.comp_injective Subtype.val_injective).isClosed_iUnion
  intro e
  exact K.isClosed_edgeCarrier e.1
theorem vertexPoint_not_mem_iUnion_edgeCarrier_notMem (v : K.Vertex) :
    K.vertexPoint v ∉ ⋃ e : {e : K.Edge // v ∉ e.1}, K.edgeCarrier e.1 := by
  intro hv
  obtain ⟨e, hve⟩ := Set.mem_iUnion.mp hv
  exact e.2 ((K.vertexPoint_mem_edgeCarrier_iff v e.1).mp hve)
 noncomputable abbrev faceFintype [CompactSpace S] : Fintype K.Face :=
  K.locallyFinite.fintypeOfCompact K.faceCarrier_nonempty
theorem finite_vertex [Finite K.Face] : Finite K.Vertex := by
  apply Finite.of_finite_univ
  have hrepr : (Set.univ : Set K.Vertex) = ⋃ f : K.Face, (K.faceVertices f : Set K.Vertex) := by
    ext v
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, true_iff]
    exact K.vertex_used v
  rw [hrepr]
  exact Set.finite_iUnion fun f ↦ (K.faceVertices f).finite_toSet
 noncomputable abbrev vertexFintype [CompactSpace S] : Fintype K.Vertex := by
  letI : Fintype K.Face := K.faceFintype
  letI : Finite K.Vertex := K.finite_vertex
  exact Fintype.ofFinite K.Vertex
noncomputable local instance compactFaceFintype [CompactSpace S] : Fintype K.Face :=
  K.faceFintype
noncomputable local instance compactVertexFintype [CompactSpace S] : Fintype K.Vertex :=
  K.vertexFintype
noncomputable abbrev compactIntrinsic [CompactSpace S] : IntrinsicTwoComplex := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  exact
    { Vertex := K.Vertex
      faces := Finset.univ.image K.faceVertices
      faces_card := by
        intro t ht
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp ht
        exact K.faceVertices_card f }
@[simp] theorem compactIntrinsic_faces [CompactSpace S] :
    K.compactIntrinsic.faces = by
      letI : Fintype K.Face := K.faceFintype
      exact Finset.univ.image K.faceVertices := rfl
theorem compactIntrinsic_face_mem [CompactSpace S] (f : K.Face) :
    K.faceVertices f ∈ K.compactIntrinsic.faces := by
  letI : Fintype K.Face := K.faceFintype
  exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
noncomputable def restrictToFace [Fintype K.Vertex] (t : Finset K.Vertex)
    (x : stdSimplex ℝ K.Vertex) (hx : ∀ v ∉ t, x v = 0) :
    stdSimplex ℝ {v // v ∈ t} := by
  refine ⟨fun v ↦ x v.1, fun v ↦ x.2.1 v.1, ?_⟩
  calc
    ∑ v : {v // v ∈ t}, x v.1 = ∑ v ∈ t, x v := by
      exact Finset.sum_coe_sort t fun v ↦ x v
    _ = ∑ v, x v := by
      apply Finset.sum_subset (Finset.subset_univ t)
      intro v _ hv
      exact hx v hv
    _ = 1 := x.2.2
theorem extendFaceCoordinates_restrictToFace [Fintype K.Vertex]
    (t : Finset K.Vertex) (x : stdSimplex ℝ K.Vertex)
    (hx : ∀ v ∉ t, x v = 0) :
    extendFaceCoordinates t (K.restrictToFace t x hx) = x := by
  funext v
  by_cases hv : v ∈ t
  · rw [extendFaceCoordinates_of_mem t _ hv]
    rfl
  · simp [extendFaceCoordinates, hv, hx v hv]
theorem exists_containingFace [CompactSpace S]
    (x : K.compactIntrinsic.realization) :
    ∃ f : K.Face, ∀ v ∉ K.faceVertices f, x.1 v = 0 := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  rcases x.2.2 with ⟨t, ht, hxt⟩
  obtain ⟨f, -, hft⟩ := Finset.mem_image.mp ht
  subst hft
  exact ⟨f, hxt⟩
noncomputable def containingFace [CompactSpace S]
    (x : K.compactIntrinsic.realization) : K.Face :=
  Classical.choose (K.exists_containingFace x)
theorem supported_on_containingFace [CompactSpace S]
    (x : K.compactIntrinsic.realization) :
    ∀ v ∉ K.faceVertices (K.containingFace x), x.1 v = 0 := by
  exact Classical.choose_spec (K.exists_containingFace x)
noncomputable def compactEval [CompactSpace S]
    (x : K.compactIntrinsic.realization) : S := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  exact K.faceMap (K.containingFace x)
    (K.restrictToFace _ ⟨x.1, x.2.1⟩ (K.supported_on_containingFace x))
theorem compactEval_eq_faceMap [CompactSpace S]
    (f : K.Face) (x : K.compactIntrinsic.realization)
    (hx : ∀ v ∉ K.faceVertices f, x.1 v = 0) :
    K.compactEval x =
      K.faceMap f (K.restrictToFace (K.faceVertices f) ⟨x.1, x.2.1⟩ hx) := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  apply K.faceMap_eq_iff.mpr
  rw [K.extendFaceCoordinates_restrictToFace,
    K.extendFaceCoordinates_restrictToFace]
private theorem continuous_faceRestriction [CompactSpace S] (f : K.Face) :
    Continuous fun x :
      {x : K.compactIntrinsic.realization //
        x ∈ K.compactIntrinsic.faceCarrier (K.faceVertices f)} ↦
      K.restrictToFace (K.faceVertices f) ⟨x.1.1, x.1.2.1⟩ x.2 := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  apply Continuous.subtype_mk
  have houter : Continuous fun x :
      {x : K.compactIntrinsic.realization //
        x ∈ K.compactIntrinsic.faceCarrier (K.faceVertices f)} ↦ x.1 :=
    continuous_subtype_val
  have hinner : Continuous fun x : K.compactIntrinsic.realization ↦ x.1 :=
    continuous_subtype_val
  exact continuous_pi fun v ↦ (continuous_apply v.1).comp (hinner.comp houter)
theorem continuous_compactEval [CompactSpace S] : Continuous K.compactEval := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  let carriers : K.Face → Set K.compactIntrinsic.realization :=
    fun f ↦ K.compactIntrinsic.faceCarrier (K.faceVertices f)
  have hclosed : ∀ f, IsClosed (carriers f) :=
    fun f ↦ K.compactIntrinsic.faceCarrier_closed (K.faceVertices f)
  have hcover : (Set.univ : Set K.compactIntrinsic.realization) = ⋃ f, carriers f := by
    rw [K.compactIntrinsic.realization_eq_iUnion_faceCarrier]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, hxt⟩
      obtain ⟨f, -, hft⟩ := Finset.mem_image.mp t.2
      refine ⟨f, ?_⟩
      simpa only [carriers, hft] using hxt
    · rintro ⟨f, hxf⟩
      exact ⟨⟨K.faceVertices f, K.compactIntrinsic_face_mem f⟩, hxf⟩
  have hlocal : ∀ f, ContinuousOn K.compactEval (carriers f) := by
    intro f
    rw [continuousOn_iff_continuous_restrict]
    have hc := (K.faceMap_continuous f).comp (K.continuous_faceRestriction f)
    convert hc using 1
    funext x
    exact K.compactEval_eq_faceMap f x.1 x.2
  exact (locallyFinite_of_finite carriers).continuous hcover.symm hclosed hlocal
theorem injective_compactEval [CompactSpace S] : Function.Injective K.compactEval := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  intro x y hxy
  have hcoeff := K.faceMap_eq_iff.mp hxy
  rw [K.extendFaceCoordinates_restrictToFace,
    K.extendFaceCoordinates_restrictToFace] at hcoeff
  exact Subtype.ext hcoeff
theorem range_compactEval [CompactSpace S] : Set.range K.compactEval = K.support := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    refine Set.mem_iUnion.mpr ⟨K.containingFace x, ?_⟩
    exact ⟨K.restrictToFace _ ⟨x.1, x.2.1⟩ (K.supported_on_containingFace x), rfl⟩
  · intro y hy
    obtain ⟨f, z, rfl⟩ := Set.mem_iUnion.mp hy
    let x0 : stdSimplex ℝ K.Vertex := stdSimplex.map Subtype.val z
    have hxSupport : ∀ v ∉ K.faceVertices f, x0 v = 0 := by
      intro v hv
      simp only [x0, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      have hempty :
          Finset.univ.filter (fun w : {w // w ∈ K.faceVertices f} ↦ w.1 = v) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hw ↦ hv (hw ▸ w.2)
      rw [hempty]
      simp
    let x : K.compactIntrinsic.realization :=
      ⟨x0, x0.2, ⟨K.faceVertices f, K.compactIntrinsic_face_mem f, hxSupport⟩⟩
    refine ⟨x, ?_⟩
    rw [K.compactEval_eq_faceMap f x hxSupport]
    apply congrArg (K.faceMap f)
    ext w
    change x0 w.1 = z w
    simp only [x0, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hfilter :
        Finset.univ.filter
          (fun q : {q // q ∈ K.faceVertices f} ↦ q.1 = w.1) = {w} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact Subtype.ext_iff.symm
    rw [hfilter]
    simp
noncomputable def toGeometricTriangulation [CompactSpace S] [T2Space S]
    (hcovers : K.support = Set.univ) : GeometricTriangulation S := by
  letI : Fintype K.Face := K.faceFintype
  letI : Fintype K.Vertex := K.vertexFintype
  let e : K.compactIntrinsic.realization ≃ S :=
    Equiv.ofBijective K.compactEval ⟨K.injective_compactEval, by
      intro y
      have hy : y ∈ K.support := by rw [hcovers]; exact Set.mem_univ y
      rw [← K.range_compactEval] at hy
      exact hy⟩
  exact
    { Vertex := K.compactIntrinsic.Vertex
      faces := K.compactIntrinsic.faces
      faces_card := K.compactIntrinsic.faces_card
      homeo := Continuous.homeoOfEquivCompactToT2 (f := e) K.continuous_compactEval }
noncomputable def onSupport [Finite K.Face] :
    LocallyFiniteTriangleComplex K.support where
  Vertex := K.Vertex
  Face := K.Face
  faceVertices := K.faceVertices
  faceVertices_card := K.faceVertices_card
  vertex_used := K.vertex_used
  faceMap := fun f x => ⟨K.faceMap f x,
    Set.mem_iUnion.mpr ⟨f, Set.mem_range_self x⟩⟩
  faceMap_continuous := fun f => by
    apply Continuous.subtype_mk
    exact K.faceMap_continuous f
  faceMap_eq_iff := by
    intro f g x y
    rw [Subtype.ext_iff]
    exact K.faceMap_eq_iff
  locallyFinite := locallyFinite_of_finite _
@[simp] theorem onSupport_faceVertices [Finite K.Face] (f : K.Face) :
    K.onSupport.faceVertices f = K.faceVertices f := rfl
@[simp] theorem onSupport_faceMap_val [Finite K.Face] (f : K.Face)
    (x : stdSimplex ℝ {v // v ∈ K.faceVertices f}) :
    (K.onSupport.faceMap f x).1 = K.faceMap f x := rfl
theorem onSupport_support [Finite K.Face] : K.onSupport.support = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨p, hp⟩
  obtain ⟨f, hpf⟩ := Set.mem_iUnion.mp hp
  obtain ⟨x, rfl⟩ := hpf
  exact Set.mem_iUnion.mpr ⟨f, ⟨x, rfl⟩⟩
theorem isCompact_support_of_finite [Finite K.Face] : IsCompact K.support := by
  letI : Fintype K.Face := Fintype.ofFinite K.Face
  exact isCompact_iUnion fun f => K.isCompact_faceCarrier f
noncomputable def finiteSupportGeometricTriangulation [Finite K.Face] [T2Space S] :
    GeometricTriangulation K.support := by
  letI : CompactSpace K.support :=
    isCompact_iff_compactSpace.mp K.isCompact_support_of_finite
  exact K.onSupport.toGeometricTriangulation K.onSupport_support
end LocallyFiniteTriangleComplex
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
noncomputable def faceStandardMap (t : K.Face)
    (x : stdSimplex ℝ {v // v ∈ t.1}) : K.realization := by
  let x0 : stdSimplex ℝ K.Vertex := stdSimplex.map Subtype.val x
  have hxSupport : ∀ v ∉ t.1, x0 v = 0 := by
    intro v hv
    simp only [x0, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hempty :
        Finset.univ.filter (fun w : {w // w ∈ t.1} ↦ w.1 = v) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hw ↦ hv (hw ▸ w.2)
    rw [hempty]
    simp
  exact ⟨x0, x0.2, ⟨t.1, t.2, hxSupport⟩⟩
noncomputable def restrictToFaceSimplex (t : K.Face) (x : K.realization)
    (hx : ∀ v ∉ t.1, x.1 v = 0) :
    stdSimplex ℝ {v // v ∈ t.1} := by
  refine ⟨fun v ↦ x.1 v.1, fun v ↦ x.2.1.1 v.1, ?_⟩
  calc
    ∑ v : {v // v ∈ t.1}, x.1 v.1 = ∑ v ∈ t.1, x.1 v := by
      exact Finset.sum_coe_sort t.1 fun v ↦ x.1 v
    _ = ∑ v, x.1 v := by
      apply Finset.sum_subset (Finset.subset_univ t.1)
      intro v _ hv
      exact hx v hv
    _ = 1 := x.2.1.2
theorem faceStandardMap_val (t : K.Face)
    (x : stdSimplex ℝ {v // v ∈ t.1}) :
    (K.faceStandardMap t x).1 = extendFaceCoordinates t.1 x := by
  funext v
  by_cases hv : v ∈ t.1
  · let w : {w // w ∈ t.1} := ⟨v, hv⟩
    change (stdSimplex.map Subtype.val x : K.Vertex → ℝ) v = _
    rw [extendFaceCoordinates_of_mem t.1 x hv]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hfilter :
        Finset.univ.filter (fun q : {q // q ∈ t.1} ↦ q.1 = v) = {w} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h ↦ Subtype.ext h
      · exact fun h ↦ congrArg Subtype.val h
    rw [hfilter]
    simp [w]
  · change (stdSimplex.map Subtype.val x : K.Vertex → ℝ) v = _
    rw [extendFaceCoordinates_of_notMem t.1 x hv]
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hempty :
        Finset.univ.filter (fun w : {w // w ∈ t.1} ↦ w.1 = v) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hw ↦ hv (hw ▸ w.2)
    rw [hempty]
    simp
theorem faceStandardMap_restrictToFaceSimplex (t : K.Face) (x : K.realization)
    (hx : ∀ v ∉ t.1, x.1 v = 0) :
    K.faceStandardMap t (K.restrictToFaceSimplex t x hx) = x := by
  apply Subtype.ext
  rw [K.faceStandardMap_val]
  funext v
  by_cases hv : v ∈ t.1
  · erw [extendFaceCoordinates_of_mem _ _ hv]
    rfl
  · rw [extendFaceCoordinates_of_notMem _ _ hv, hx v hv]
theorem continuous_faceStandardMap (t : K.Face) : Continuous (K.faceStandardMap t) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (stdSimplex.continuous_map Subtype.val)
noncomputable def toLocallyFiniteTriangleComplex {S : Type*} [TopologicalSpace S]
    (hused : ∀ v : K.Vertex, ∃ t ∈ K.faces, v ∈ t)
    (e : K.realization → S) (he : _root_.Topology.IsEmbedding e) :
    LocallyFiniteTriangleComplex S where
  Vertex := K.Vertex
  Face := K.Face
  faceVertices := fun t ↦ t.1
  faceVertices_card := fun t ↦ K.faces_card t.1 t.2
  vertex_used := by
    intro v
    obtain ⟨t, ht, hvt⟩ := hused v
    exact ⟨⟨t, ht⟩, hvt⟩
  faceMap := fun t x ↦ e (K.faceStandardMap t x)
  faceMap_continuous := fun t ↦ he.continuous.comp (K.continuous_faceStandardMap t)
  faceMap_eq_iff := by
    intro f g x y
    constructor
    · intro hxy
      have hsource : K.faceStandardMap f x = K.faceStandardMap g y := he.injective hxy
      rw [← K.faceStandardMap_val f x, ← K.faceStandardMap_val g y]
      exact congrArg Subtype.val hsource
    · intro hxy
      apply congrArg e
      apply Subtype.ext
      simpa only [K.faceStandardMap_val] using hxy
  locallyFinite := locallyFinite_of_finite _
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

section
/- Anchors -/
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
def standardTriangleVertex : Fin 3 → Plane :=
  ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]]
theorem standardTriangle_not_collinear :
    ¬ Collinear ℝ ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]} : Set Plane) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert _ _)).mp hcol
  obtain ⟨rB, hB⟩ := hv !₂[(1 : ℝ), 0] (by simp)
  obtain ⟨rC, hC⟩ := hv !₂[(0 : ℝ), 1] (by simp)
  have hB0 := congrArg (fun p : Plane => p 0) hB
  have hC0 := congrArg (fun p : Plane => p 0) hC
  have hC1 := congrArg (fun p : Plane => p 1) hC
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_zero] at hB0 hC0 hC1
  rcases mul_eq_zero.mp hC0.symm with h | h
  · rw [h, zero_mul] at hC1
    exact one_ne_zero hC1
  · rw [h, mul_zero] at hB0
    exact one_ne_zero hB0
theorem standardTriangleVertex_affineIndependent :
    AffineIndependent ℝ standardTriangleVertex :=
  affineIndependent_iff_not_collinear_set.mpr standardTriangle_not_collinear
theorem standardTriangleVertex_injective :
    Function.Injective standardTriangleVertex :=
  standardTriangleVertex_affineIndependent.injective
theorem standardTriangleVertex_triple_affineIndependent (a b c : Fin 3)
    (h : Function.Injective ![a, b, c]) :
    AffineIndependent ℝ
      ![standardTriangleVertex a, standardTriangleVertex b, standardTriangleVertex c] := by
  have he : ![standardTriangleVertex a, standardTriangleVertex b, standardTriangleVertex c]
      = standardTriangleVertex ∘ ![a, b, c] := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact standardTriangleVertex_affineIndependent.comp_embedding ⟨![a, b, c], h⟩
def standardTriangleCircle : PolygonalCircle where
  n := 3
  three_le := le_rfl
  vertex := standardTriangleVertex
  adjacent_ne := fun i =>
    standardTriangleVertex_injective.ne ((by decide : ∀ j : ZMod 3, j ≠ j + 1) i)
  consecutive_inter := by
    intro i
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hcase with rfl | rfl | rfl
    · rw [show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3) + 2 = 2 by decide]
      exact segment_inter_segment_of_affineIndependent
        (standardTriangleVertex_triple_affineIndependent 0 1 2 (by decide))
    · rw [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide]
      exact segment_inter_segment_of_affineIndependent
        (standardTriangleVertex_triple_affineIndependent 1 2 0 (by decide))
    · rw [show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide]
      exact segment_inter_segment_of_affineIndependent
        (standardTriangleVertex_triple_affineIndependent 2 0 1 (by decide))
  nonadjacent_disjoint := fun i j h₁ h₂ h₃ =>
    absurd ((by decide : ∀ i j : ZMod 3, i ≠ j → i ≠ j + 1 → j = i + 1) i j h₁ h₂) h₃
noncomputable def planeAffineBasisOfTriple (p : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) : AffineBasis (Fin 3) ℝ Plane where
  toFun := p
  ind' := hp
  tot' := hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])
theorem interior_convexHull_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) :
    interior (convexHull ℝ (Set.range b)) = {x | ∀ i, 0 < b.coord i x} := by
  have hC : convexHull ℝ (Set.range b) = {x | ∀ i, 0 ≤ b.coord i x} :=
    b.convexHull_eq_nonneg_coord
  apply Set.Subset.antisymm
  · intro x hx
    have hxC : x ∈ convexHull ℝ (Set.range b) := interior_subset hx
    have hxnonneg : ∀ i, 0 ≤ b.coord i x := by rwa [hC] at hxC
    intro i
    apply lt_of_le_of_ne (hxnonneg i)
    intro hzero
    have hzero' : b.coord i x = 0 := hzero.symm
    have hxi : x ≠ b i := by
      intro hxi
      rw [hxi, b.coord_apply_eq] at hzero'
      norm_num at hzero'
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hx)
    let d := dist (b i) x
    have hd : 0 < d := by
      dsimp [d]
      exact dist_pos.mpr hxi.symm
    let δ := ε / (2 * d)
    have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hd)
    let y := AffineMap.lineMap (b i) x (1 + δ)
    have hyball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball]
      dsimp [y]
      rw [dist_lineMap_right, show (1 : ℝ) - (1 + δ) = -δ by ring,
        norm_neg, Real.norm_eq_abs, abs_of_pos hδ]
      change δ * d < ε
      dsimp [δ]
      have hdne : d ≠ 0 := hd.ne'
      have heq : ε / (2 * d) * d = ε / 2 := by
        field_simp [hdne]
      rw [heq]
      linarith
    have hyC := hball hyball
    have hycoord : 0 ≤ b.coord i y := by
      rw [hC] at hyC
      exact hyC i
    have hcoord : b.coord i y = -δ := by
      dsimp [y]
      rw [AffineMap.apply_lineMap, b.coord_apply_eq, hzero']
      simp [AffineMap.lineMap_apply_module]
    rw [hcoord] at hycoord
    linarith
  · intro x hx
    let P : Set Plane := ⋂ i : Fin 3, (b.coord i) ⁻¹' Set.Ioi 0
    have hPopen : IsOpen P := by
      dsimp [P]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage
        (b.coord i).continuous_of_finiteDimensional
    have hxP : x ∈ P := by
      simp only [P, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
      exact hx
    apply interior_maximal _ hPopen hxP
    intro y hy
    rw [hC]
    intro i
    have : 0 < b.coord i y := by
      have hi := Set.mem_iInter.mp hy i
      simpa only [Set.mem_preimage, Set.mem_Ioi] using hi
    exact this.le
noncomputable def standardTriangleAffineBasis : AffineBasis (Fin 3) ℝ Plane :=
  planeAffineBasisOfTriple standardTriangleVertex standardTriangleVertex_affineIndependent
noncomputable def standardTriangleSimplex : Affine.Simplex ℝ Plane 2 where
  points := standardTriangleVertex
  independent := standardTriangleVertex_affineIndependent
theorem standardTriangleCircle_carrier :
    standardTriangleCircle.carrier =
      frontier (convexHull ℝ (Set.range standardTriangleVertex)) := by
  let S := standardTriangleSimplex
  have hclosed : IsClosed (convexHull ℝ (Set.range standardTriangleVertex)) :=
    ((Set.finite_range standardTriangleVertex).isCompact_convexHull ℝ).isClosed
  rw [hclosed.frontier_eq]
  have hinter : interior (convexHull ℝ (Set.range standardTriangleVertex)) =
      S.interior := by
    have hrange : Set.range (standardTriangleAffineBasis : Fin 3 → Plane) =
        Set.range standardTriangleVertex := rfl
    rw [← hrange, interior_convexHull_affineBasis standardTriangleAffineBasis]
    ext x
    simp only [Affine.Simplex.interior, Affine.Simplex.setInterior, Set.mem_setOf_eq]
    constructor
    · intro hx
      let w : Fin 3 → ℝ := fun i => standardTriangleAffineBasis.coord i x
      refine ⟨w, standardTriangleAffineBasis.sum_coord_apply_eq_one x, ?_, ?_⟩
      · intro i
        have hi := hx i
        constructor
        · exact hi
        · have hsum := standardTriangleAffineBasis.sum_coord_apply_eq_one x
          rw [Fin.sum_univ_three] at hsum
          have h0 := hx (0 : Fin 3)
          have h1 := hx (1 : Fin 3)
          have h2 := hx (2 : Fin 3)
          fin_cases i <;> dsimp [w] <;> nlinarith
      · exact standardTriangleAffineBasis.affineCombination_coord_eq_self x
    · rintro ⟨w, hw, hwI, hwx⟩ i
      have hwx' : (Finset.univ.affineCombination ℝ
          (standardTriangleAffineBasis : Fin 3 → Plane)) w = x := by
        have hb : (standardTriangleAffineBasis : Fin 3 → Plane) =
            standardTriangleVertex := rfl
        rw [hb]
        simpa [S, standardTriangleSimplex] using hwx
      have hcoord := congrArg (standardTriangleAffineBasis.coord i) hwx'.symm
      rw [standardTriangleAffineBasis.coord_apply_combination_of_mem
        (Finset.mem_univ i) hw] at hcoord
      exact hcoord ▸ (hwI i).1
  have hclosedInterior : S.closedInterior =
      convexHull ℝ (Set.range standardTriangleVertex) := by
    exact (Affine.Simplex.convexHull_eq_closedInterior S).symm
  rw [← hclosedInterior]
  change standardTriangleCircle.carrier = S.closedInterior \ interior S.closedInterior
  rw [show interior S.closedInterior = S.interior by
    rw [hclosedInterior, hinter], S.closedInterior_sdiff_interior]
  have hface0 : (S.faceOpposite 0).closedInterior =
      segment ℝ (standardTriangleVertex 1) (standardTriangleVertex 2) := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior (S.faceOpposite 0),
      S.range_faceOpposite_points]
    have himage : standardTriangleVertex '' ({0}ᶜ : Set (Fin 3)) =
        {standardTriangleVertex 1, standardTriangleVertex 2} := by
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        fin_cases j <;> simp at hj ⊢
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rw [show S.points = standardTriangleVertex by rfl, himage, convexHull_pair]
  have hface1 : (S.faceOpposite 1).closedInterior =
      segment ℝ (standardTriangleVertex 0) (standardTriangleVertex 2) := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior (S.faceOpposite 1),
      S.range_faceOpposite_points]
    have himage : standardTriangleVertex '' ({1}ᶜ : Set (Fin 3)) =
        {standardTriangleVertex 0, standardTriangleVertex 2} := by
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        fin_cases j <;> simp at hj ⊢
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rw [show S.points = standardTriangleVertex by rfl, himage, convexHull_pair]
  have hface2 : (S.faceOpposite 2).closedInterior =
      segment ℝ (standardTriangleVertex 0) (standardTriangleVertex 1) := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior (S.faceOpposite 2),
      S.range_faceOpposite_points]
    have himage : standardTriangleVertex '' ({2}ᶜ : Set (Fin 3)) =
        {standardTriangleVertex 0, standardTriangleVertex 1} := by
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        fin_cases j <;> simp at hj ⊢
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    rw [show S.points = standardTriangleVertex by rfl, himage, convexHull_pair]
  ext x
  simp only [PolygonalCircle.carrier, PolygonalCircle.edgeSegment, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    have hcases : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 := hcases i
    rcases hcase with rfl | rfl | rfl
    · refine ⟨2, ?_⟩
      rw [hface2]
      change x ∈ segment ℝ (standardTriangleVertex 0)
        (standardTriangleVertex ((0 : ZMod 3) + (1 : ZMod 3))) at hi
      rw [show (0 : ZMod 3) + (1 : ZMod 3) = 1 by decide] at hi
      convert hi using 1 <;> rfl
    · refine ⟨0, ?_⟩
      rw [hface0]
      change x ∈ segment ℝ (standardTriangleVertex 1)
        (standardTriangleVertex ((1 : ZMod 3) + (1 : ZMod 3))) at hi
      rw [show (1 : ZMod 3) + (1 : ZMod 3) = 2 by decide] at hi
      convert hi using 1 <;> rfl
    · refine ⟨1, ?_⟩
      rw [hface1, segment_symm]
      change x ∈ segment ℝ (standardTriangleVertex 2)
        (standardTriangleVertex ((2 : ZMod 3) + (1 : ZMod 3))) at hi
      rw [show (2 : ZMod 3) + (1 : ZMod 3) = 0 by decide] at hi
      convert hi using 1 <;> rfl
  · rintro ⟨i, hi⟩
    have hcases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases hcases i with rfl | rfl | rfl
    · rw [hface0] at hi
      refine ⟨1, ?_⟩
      change x ∈ segment ℝ (standardTriangleVertex 1)
        (standardTriangleVertex ((1 : ZMod 3) + (1 : ZMod 3)))
      rw [show (1 : ZMod 3) + (1 : ZMod 3) = 2 by decide]
      convert hi using 1 <;> rfl
    · rw [hface1] at hi
      refine ⟨2, ?_⟩
      change x ∈ segment ℝ (standardTriangleVertex 2)
        (standardTriangleVertex ((2 : ZMod 3) + (1 : ZMod 3)))
      rw [show (2 : ZMod 3) + (1 : ZMod 3) = 0 by decide, segment_symm]
      exact hi
    · rw [hface2] at hi
      refine ⟨0, ?_⟩
      change x ∈ segment ℝ (standardTriangleVertex 0)
        (standardTriangleVertex ((0 : ZMod 3) + (1 : ZMod 3)))
      rw [show (0 : ZMod 3) + (1 : ZMod 3) = 1 by decide]
      convert hi using 1 <;> rfl
noncomputable abbrev standardTrianglePlaneComplex : PlaneComplex where
  Vertex := Fin 3
  position := standardTriangleVertex
  position_injective := standardTriangleVertex_injective
  simplexes := Finset.univ.powerset.filter (·.Nonempty)
  nonempty_of_mem := fun _ hs => (Finset.mem_filter.mp hs).2
  card_le_three := by decide
  down_closed := by decide
  affineIndependent := fun s _ =>
    standardTriangleVertex_affineIndependent.comp_embedding (Function.Embedding.subtype _)
  face_inter := by
    intro s _ t _
    classical
    have hS : AffineIndependent ℝ
        ((↑) : (Finset.univ.image standardTriangleVertex) → Plane) :=
      affineIndependent_finset_coe standardTriangleVertex_affineIndependent fun a ha => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
        exact ⟨i, hi⟩
    have hmain := hS.convexHull_inter
      (t₁ := s.image standardTriangleVertex) (t₂ := t.image standardTriangleVertex)
      (Finset.image_subset_image (Finset.subset_univ s))
      (Finset.image_subset_image (Finset.subset_univ t))
    rw [← Finset.coe_inter, ← Finset.image_inter s t standardTriangleVertex_injective] at hmain
    simpa [Finset.coe_image] using hmain.symm
@[simp] theorem standardTrianglePlaneComplex_position :
    standardTrianglePlaneComplex.position = standardTriangleVertex := rfl
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

section
/- CommonSubdivision -/
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open scoped Topology Pointwise
namespace PlaneComplex
variable (K : PlaneComplex)
noncomputable abbrev toTriangleMesh : TriangleMesh where
  Vertex := K.Vertex
  position := K.position
  position_injective := K.position_injective
  triangles := K.cells
  card_triangle := fun _ ht => K.card_of_mem_cells ht
  affineIndependent_triangle := fun t ht => K.affineIndependent t (K.mem_simplexes_of_mem_cells ht)
  triangle_inter := fun s hs t ht =>
    K.face_inter s (K.mem_simplexes_of_mem_cells hs) t (K.mem_simplexes_of_mem_cells ht)
end PlaneComplex
end LeanEval.Topology.ClassificationOfSurfaces.Moise

end

section
/- IntrinsicSubdivision -/
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace PlaneComplex
variable (K : PlaneComplex)
 abbrev toIntrinsic : IntrinsicTwoComplex where
  Vertex := K.Vertex
  faces := K.cells
  faces_card := fun _ ht => K.card_of_mem_cells ht
@[simp] theorem toIntrinsic_faces : K.toIntrinsic.faces = K.cells := rfl
noncomputable def baryEvalAffine : (K.Vertex → ℝ) →ᵃ[ℝ] Plane :=
  (∑ v, (LinearMap.proj v).smulRight (K.position v)).toAffineMap
@[simp] theorem baryEvalAffine_apply (x : K.Vertex → ℝ) :
    K.baryEvalAffine x = K.baryEval x := by
  simp [baryEvalAffine, baryEval]
noncomputable def faceCoords (T : K.toTriangleMesh.Triangle) :
    Plane →ᵃ[ℝ] (K.Vertex → ℝ) := by
  classical
  let b := affineBasisOfTriangle
    (K.toTriangleMesh.position ∘ K.toTriangleMesh.orderedVertex T)
    (K.toTriangleMesh.orderedVertex_affineIndependent T)
  exact AffineMap.pi fun v =>
    if hv : v ∈ T.1 then
      b.coord (K.toTriangleMesh.triangleEquiv T ⟨v, hv⟩)
    else
      AffineMap.const ℝ Plane 0
@[simp] theorem faceCoords_apply_of_mem (T : K.toTriangleMesh.Triangle)
    {v : K.Vertex} (hv : v ∈ T.1) (p : Plane) :
    K.faceCoords T p v =
      (affineBasisOfTriangle
        (K.toTriangleMesh.position ∘ K.toTriangleMesh.orderedVertex T)
        (K.toTriangleMesh.orderedVertex_affineIndependent T)).coord
          (K.toTriangleMesh.triangleEquiv T ⟨v, hv⟩) p := by
  classical
  simp [faceCoords, hv]
@[simp] theorem faceCoords_apply_of_notMem (T : K.toTriangleMesh.Triangle)
    {v : K.Vertex} (hv : v ∉ T.1) (p : Plane) :
    K.faceCoords T p v = 0 := by
  classical
  simp [faceCoords, hv]
theorem faceCoords_support (T : K.toTriangleMesh.Triangle) (p : Plane) :
    ∀ v ∉ T.1, K.faceCoords T p v = 0 :=
  fun _ hv => K.faceCoords_apply_of_notMem T hv p
theorem sum_faceCoords (T : K.toTriangleMesh.Triangle) (p : Plane) :
    ∑ v, K.faceCoords T p v = 1 := by
  classical
  let b := affineBasisOfTriangle
    (K.toTriangleMesh.position ∘ K.toTriangleMesh.orderedVertex T)
    (K.toTriangleMesh.orderedVertex_affineIndependent T)
  rw [K.sum_eq_sum_of_support (K.faceCoords_support T p)]
  erw [← Finset.sum_coe_sort]
  calc
    ∑ v : T.1, K.faceCoords T p v.1 =
        ∑ v : T.1, b.coord (K.toTriangleMesh.triangleEquiv T v) p := by
      apply Finset.sum_congr rfl
      intro v hv
      exact K.faceCoords_apply_of_mem T v.2 p
    _ = ∑ i : Fin 3, b.coord i p :=
      (K.toTriangleMesh.triangleEquiv T).sum_comp (fun i => b.coord i p)
    _ = 1 := b.sum_coord_apply_eq_one p
theorem orderedVertex_triangleEquiv (T : K.toTriangleMesh.Triangle) (v : T.1) :
    K.toTriangleMesh.orderedVertex T (K.toTriangleMesh.triangleEquiv T v) = v.1 := by
  simp [TriangleMesh.orderedVertex]
theorem baryEval_faceCoords (T : K.toTriangleMesh.Triangle) (p : Plane) :
    K.baryEval (K.faceCoords T p) = p := by
  classical
  let b := affineBasisOfTriangle
    (K.toTriangleMesh.position ∘ K.toTriangleMesh.orderedVertex T)
    (K.toTriangleMesh.orderedVertex_affineIndependent T)
  rw [K.baryEval_eq_sum_of_support (K.faceCoords_support T p)]
  erw [← Finset.sum_coe_sort]
  calc
    ∑ v : T.1, K.faceCoords T p v.1 • K.position v.1 =
        ∑ v : T.1, b.coord (K.toTriangleMesh.triangleEquiv T v) p •
          K.position v.1 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [K.faceCoords_apply_of_mem T v.2 p]
    _ = ∑ i : Fin 3, b.coord i p •
          K.position (K.toTriangleMesh.orderedVertex T i) := by
      calc
        _ = ∑ v : T.1, b.coord (K.toTriangleMesh.triangleEquiv T v) p •
            K.position (K.toTriangleMesh.orderedVertex T
              (K.toTriangleMesh.triangleEquiv T v)) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [K.orderedVertex_triangleEquiv T v]
        _ = _ :=
          (K.toTriangleMesh.triangleEquiv T).sum_comp
            (fun i => b.coord i p • K.position (K.toTriangleMesh.orderedVertex T i))
    _ = p := by
      change ∑ i : Fin 3, b.coord i p • b i = p
      exact b.linear_combination_coord_eq_self p
theorem faceCoords_position (T : K.toTriangleMesh.Triangle) {v : K.Vertex}
    (hv : v ∈ T.1) :
    K.faceCoords T (K.position v) = Pi.single v 1 := by
  apply K.baryEval_injOn_face (K.mem_simplexes_of_mem_cells T.2)
  · exact K.faceCoords_support T (K.position v)
  · intro w hw
    have hwv : w ≠ v := by
      intro h
      subst w
      exact hw hv
    simp [hwv]
  · exact K.sum_faceCoords T (K.position v)
  · simp
  · rw [K.baryEval_faceCoords]
    simp [PlaneComplex.baryEval]
theorem realizationHomeomorph_symm_mem_faceCarrier (hpure : K.IsPure2)
    (T : K.toTriangleMesh.Triangle) (p : K.support)
    (hp : p.1 ∈ K.cellCarrier T.1) :
    (K.realizationHomeomorph hpure).symm p ∈ K.toIntrinsic.faceCarrier T.1 := by
  classical
  obtain ⟨x, hxsupp, hx0, hx1, hxeval⟩ := K.exists_weights_of_mem_cellCarrier hp
  let z : K.toIntrinsic.realization :=
    ⟨x, ⟨hx0, hx1⟩, T.1, T.2, hxsupp⟩
  have hz : (K.realizationHomeomorph hpure).symm p = z := by
    have hzimage : K.realizationHomeomorph hpure z = p := by
      apply Subtype.ext
      exact hxeval
    calc
      (K.realizationHomeomorph hpure).symm p =
          (K.realizationHomeomorph hpure).symm
            (K.realizationHomeomorph hpure z) := congrArg _ hzimage.symm
      _ = z := (K.realizationHomeomorph hpure).symm_apply_apply z
  rw [hz]
  exact hxsupp
theorem realizationHomeomorph_symm_val_eq_faceCoords (hpure : K.IsPure2)
    (T : K.toTriangleMesh.Triangle) (p : K.support)
    (hp : p.1 ∈ K.cellCarrier T.1) :
    ((K.realizationHomeomorph hpure).symm p).1 = K.faceCoords T p.1 := by
  let z := (K.realizationHomeomorph hpure).symm p
  apply K.baryEval_injOn_face (K.mem_simplexes_of_mem_cells T.2)
  · exact K.realizationHomeomorph_symm_mem_faceCarrier hpure T p hp
  · exact K.faceCoords_support T p.1
  · exact z.2.1.2
  · exact K.sum_faceCoords T p.1
  · calc
      K.baryEval z.1 = (K.realizationHomeomorph hpure z).1 := by
        rw [K.realizationHomeomorph_apply]
      _ = p.1 := congrArg Subtype.val
        ((K.realizationHomeomorph hpure).apply_symm_apply p)
      _ = K.baryEval (K.faceCoords T p.1) := (K.baryEval_faceCoords T p.1).symm
theorem realizationHomeomorph_image_faceCarrier (hpure : K.IsPure2)
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    (fun x : K.toIntrinsic.realization => (K.realizationHomeomorph hpure x).1) ''
        K.toIntrinsic.faceCarrier s = K.cellCarrier s := by
  classical
  apply Set.Subset.antisymm
  · rintro p ⟨x, hx, rfl⟩
    change (K.realizationHomeomorph hpure x).1 ∈ K.cellCarrier s
    rw [K.realizationHomeomorph_apply]
    exact K.baryEval_mem_cellCarrier hx x.2.1.1 x.2.1.2
  · intro p hp
    obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
    have htcell : t ∈ K.cells := Finset.mem_filter.mpr ⟨ht, htcard⟩
    obtain ⟨x, hxsupp, hx0, hx1, hxeval⟩ := K.exists_weights_of_mem_cellCarrier hp
    have hxt : ∀ v ∉ t, x v = 0 := fun v hv => hxsupp v (fun hvs => hv (hst hvs))
    let z : K.toIntrinsic.realization :=
      ⟨x, ⟨hx0, hx1⟩, ⟨t, htcell, hxt⟩⟩
    refine ⟨z, hxsupp, ?_⟩
    change (K.realizationHomeomorph hpure z).1 = p
    rw [K.realizationHomeomorph_apply]
    exact hxeval
end PlaneComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval

end

section
/- ConeExtension -/
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open scoped Topology Pointwise
theorem IsTriangle.convex {C : Set Plane} (hC : IsTriangle C) : Convex ℝ C := by
  obtain ⟨p, -, rfl⟩ := hC
  exact convex_convexHull ℝ (Set.range p)
theorem IsTriangle.isCompact {C : Set Plane} (hC : IsTriangle C) : IsCompact C := by
  obtain ⟨p, -, rfl⟩ := hC
  exact (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)
theorem IsTriangle.frontier_nonempty {C : Set Plane} (hC : IsTriangle C) :
    (frontier C).Nonempty := by
  obtain ⟨p, -, rfl⟩ := hC
  apply nonempty_frontier_iff.mpr
  constructor
  · exact ⟨p 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
  · intro h
    have hb := ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isBounded
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ Plane hb
theorem exists_frontier_endpoint {S : Set Plane} (hS : Convex ℝ S) (hcompact : IsCompact S)
    {c x : Plane} (hc : c ∈ interior S) (hx : x ∈ S)
    (hfrontier : (frontier S).Nonempty) :
    ∃ y ∈ frontier S, x ∈ segment ℝ c y := by
  let T : Set Plane := (-c) +ᵥ S
  have hTconv : Convex ℝ T := hS.vadd (-c)
  have hTcompact : IsCompact T := hcompact.vadd (-c)
  have hzero : 0 ∈ interior T := by
    change 0 ∈ interior ((-c) +ᵥ S)
    rw [interior_vadd]
    exact ⟨c, hc, by simp⟩
  have hTnhds : T ∈ nhds 0 := mem_interior_iff_mem_nhds.mp hzero
  have hTabs : Absorbent ℝ T := absorbent_nhds_zero hTnhds
  have hTbounded : Bornology.IsVonNBounded ℝ T :=
    NormedSpace.isVonNBounded_of_isBounded ℝ hTcompact.isBounded
  let v : Plane := x - c
  have hvT : v ∈ T := by
    exact ⟨x, hx, by simp [v, sub_eq_add_neg, add_comm]⟩
  by_cases hv : v = 0
  · obtain ⟨y, hy⟩ := hfrontier
    refine ⟨y, hy, ?_⟩
    have hxc : x = c := sub_eq_zero.mp hv
    rw [hxc]
    exact left_mem_segment ℝ c y
  · let g : ℝ := gauge T v
    have hgpos : 0 < g := (gauge_pos hTabs hTbounded).mpr hv
    have hgle : g ≤ 1 := gauge_le_one_of_mem hvT
    let y0 : Plane := g⁻¹ • v
    have hyGauge : gauge T y0 = 1 := by
      change gauge T (g⁻¹ • v) = 1
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgpos.le)]
      simp [g, hgpos.ne']
    have hy0 : y0 ∈ frontier T :=
      mem_frontier_of_gauge_eq_one hTconv (mem_of_mem_nhds hTnhds) hTabs hyGauge
    let y : Plane := c + y0
    have himage : (Homeomorph.addLeft c : Plane ≃ₜ Plane) '' T = S := by
      ext z
      simp only [Homeomorph.coe_addLeft, Set.mem_image, T, Set.mem_vadd_set]
      constructor
      · rintro ⟨w, ⟨q, hq, hqw⟩, rfl⟩
        simpa [← hqw] using hq
      · intro hz
        exact ⟨-c + z, ⟨z, hz, by simp⟩, by simp⟩
    have hy : y ∈ frontier S := by
      have hfront := (Homeomorph.addLeft c : Plane ≃ₜ Plane).image_frontier T
      rw [himage] at hfront
      rw [← hfront]
      exact ⟨y0, hy0, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [segment_eq_image_lineMap]
    refine ⟨g, ⟨hgpos.le, hgle⟩, ?_⟩
    simp [y, y0, v, AffineMap.lineMap_apply_module, g, hgpos.ne']
    module
end LeanEval.Topology.ClassificationOfSurfaces.Moise

end

section
/- AdaptiveOpenComplex -/
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open scoped Topology Pointwise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
theorem exists_adjacent_get_of_pairwise_le {α : Type*} (L : List α) (f : α → ℝ)
    (hlength : 2 ≤ L.length)
    (hpair : L.Pairwise fun a b ↦ f a ≤ f b) {r : ℝ}
    (hfirst : f (L.get ⟨0, by omega⟩) ≤ r)
    (hlast : r ≤ f (L.get ⟨L.length - 1, by omega⟩)) :
    ∃ j : Fin (L.length - 1),
      f (L.get ⟨j.1, by omega⟩) ≤ r ∧
        r ≤ f (L.get ⟨j.1 + 1, by omega⟩) := by
  classical
  let A : Finset (Fin L.length) :=
    Finset.univ.filter fun k ↦ f (L.get k) ≤ r
  have hA : A.Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfirst
  let k : Fin L.length := A.max' hA
  have hkA : k ∈ A := Finset.max'_mem A hA
  have hkLower : f (L.get k) ≤ r := by
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using hkA
  by_cases hkLast : k.1 = L.length - 1
  · let prev : Fin L.length := ⟨L.length - 2, by omega⟩
    let last : Fin L.length := ⟨L.length - 1, by omega⟩
    have hklastFin : k = last := Fin.ext hkLast
    rw [hklastFin] at hkLower
    let j : Fin (L.length - 1) := ⟨L.length - 2, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · have hprev : f (L.get prev) ≤ f (L.get last) := by
        apply hpair.rel_get_of_lt
        exact Fin.mk_lt_mk.mpr (by omega)
      simpa only [j, prev, last] using hprev.trans hkLower
    · have hjNext : (⟨j.1 + 1, by omega⟩ : Fin L.length) = last := by
        apply Fin.ext
        dsimp only [j, last]
        omega
      rw [hjNext]
      simpa only [last] using hlast
  · have hkBeforeLast : k.1 < L.length - 1 := by omega
    let j : Fin (L.length - 1) := ⟨k.1, hkBeforeLast⟩
    let kNext : Fin L.length := ⟨k.1 + 1, by omega⟩
    have hkNextUpper : r ≤ f (L.get kNext) := by
      apply le_of_not_ge
      intro hkNextLower
      have hkNextA : kNext ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hkNextLower
      have hle : kNext ≤ k := Finset.le_max' A kNext hkNextA
      change k.1 + 1 ≤ k.1 at hle
      omega
    refine ⟨j, ?_, ?_⟩
    · simpa only [j] using hkLower
    · simpa only [j, kNext] using hkNextUpper
noncomputable def faceCenterSimplex (t : K.Face) :
    stdSimplex ℝ {v // v ∈ t.1} := by
  let x : {v // v ∈ t.1} → ℝ := fun _ ↦ 1 / 3
  refine ⟨x, ?_, ?_⟩
  · intro v
    dsimp only [x]
    norm_num
  · change ∑ _ : {v // v ∈ t.1}, (1 / 3 : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      K.faces_card t.1 t.2]
    norm_num
end IntrinsicTwoComplex
end LeanEval.Topology.ClassificationOfSurfaces.Moise

end

section
/- IntrinsicFaceModel -/
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open scoped BigOperators Topology
theorem standardTrianglePlaneComplex_pure : standardTrianglePlaneComplex.IsPure2 := by
  intro s hs
  refine ⟨Finset.univ, ?_, Finset.subset_univ s, ?_⟩
  · change (Finset.univ : Finset (Fin 3)) ∈
      (Finset.univ.powerset.filter fun t : Finset (Fin 3) => t.Nonempty)
    simp
  · change (Finset.univ : Finset (Fin 3)).card = 3
    decide
theorem standardTriangle_univ_mem_cells :
    (Finset.univ : Finset (Fin 3)) ∈ standardTrianglePlaneComplex.cells := by
  change (Finset.univ : Finset (Fin 3)) ∈
    (Finset.univ.powerset.filter fun t : Finset (Fin 3) => t.Nonempty).filter
      fun t => t.card = 3
  decide
noncomputable def standardTriangleMeshFace :
    standardTrianglePlaneComplex.toTriangleMesh.Triangle :=
  ⟨Finset.univ, standardTriangle_univ_mem_cells⟩
theorem standardTrianglePlaneComplex_support :
    standardTrianglePlaneComplex.support =
      convexHull ℝ (Set.range standardTriangleVertex) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [PlaneComplex.support] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    rw [PlaneComplex.cellCarrier] at hxs
    apply convexHull_mono _ hxs
    rintro y ⟨i, hi, rfl⟩
    exact ⟨i, rfl⟩
  · intro x hx
    apply standardTrianglePlaneComplex.cellCarrier_subset_support
      (standardTrianglePlaneComplex.mem_simplexes_of_mem_cells
        standardTriangle_univ_mem_cells)
    rw [PlaneComplex.cellCarrier]
    change x ∈ convexHull ℝ
      (standardTriangleVertex '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)))
    simpa only [Finset.coe_univ, Set.image_univ] using hx
theorem standardTriangle_cellCarrier_univ :
    standardTrianglePlaneComplex.cellCarrier (Finset.univ : Finset (Fin 3)) =
      standardTrianglePlaneComplex.support := by
  rw [PlaneComplex.cellCarrier, standardTrianglePlaneComplex_position]
  change convexHull ℝ
    (standardTriangleVertex '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))) = _
  rw [Finset.coe_univ, Set.image_univ, ← standardTrianglePlaneComplex_support]
theorem standardTrianglePlaneComplex_isTriangle :
    IsTriangle standardTrianglePlaneComplex.support := by
  exact ⟨standardTriangleVertex, standardTriangleVertex_affineIndependent,
    standardTrianglePlaneComplex_support⟩
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
@[simp] theorem finEquiv_symm_three (i : ZMod 3) :
    (ZMod.finEquiv 3).symm i = i := rfl
noncomputable abbrev faceVertexEmbedding (t : K.Face) : Fin 3 ↪ K.Vertex where
  toFun i := (K.faceVertexEquiv t i).1
  inj' := fun _ _ hij => (K.faceVertexEquiv t).injective (Subtype.ext hij)
noncomputable def faceStandardEdge (i : ZMod 3) : Finset (Fin 3) :=
  {(ZMod.finEquiv 3).symm i, (ZMod.finEquiv 3).symm (i + 1)}
theorem faceVertexEmbedding_cyclic (t : K.Face) (i : ZMod 3) :
    K.faceVertexEmbedding t ((ZMod.finEquiv 3).symm i) = K.faceVertex t i := rfl
theorem faceStandardEdge_map (t : K.Face) (i : ZMod 3) :
    (faceStandardEdge i).map (K.faceVertexEmbedding t) = (K.faceEdge t i).1 := by
  simp only [faceStandardEdge, Finset.map_insert, Finset.map_singleton,
    faceVertexEmbedding, K.faceEdge_val]
  rfl
theorem faceStandardEdge_mem_simplexes (i : ZMod 3) :
    faceStandardEdge i ∈ standardTrianglePlaneComplex.simplexes := by
  change faceStandardEdge i ∈
    (Finset.univ.powerset.filter fun t : Finset (Fin 3) => t.Nonempty)
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  exact ⟨i, Finset.mem_insert_self i {i + 1}⟩
theorem standard_cellCarrier_faceStandardEdge (i : ZMod 3) :
    standardTrianglePlaneComplex.cellCarrier (faceStandardEdge i) =
      standardTriangleCircle.edgeSegment i := by
  change standardTrianglePlaneComplex.cellCarrier (faceStandardEdge i) =
    segment ℝ (standardTriangleVertex ((ZMod.finEquiv 3).symm i))
      (standardTriangleVertex ((ZMod.finEquiv 3).symm (i + 1)))
  rw [PlaneComplex.cellCarrier, ← convexHull_pair]
  congr 1
  ext p
  constructor
  · rintro ⟨j, hj, rfl⟩
    change j ∈ ({(ZMod.finEquiv 3).symm i,
      (ZMod.finEquiv 3).symm (i + 1)} : Finset (Fin 3)) at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl rfl
    · have hj' := Finset.mem_singleton.mp hj
      subst j
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(ZMod.finEquiv 3).symm i, Finset.mem_insert_self _ _, rfl⟩
    · exact ⟨(ZMod.finEquiv 3).symm (i + 1),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
theorem standardTriangle_oneSkeleton_support :
    standardTrianglePlaneComplex.oneSkeleton.support =
      standardTriangleCircle.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [PlaneComplex.support] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    have hsData := standardTrianglePlaneComplex.mem_oneSkeleton_simplexes.mp hs
    have hsSide : ∃ i : ZMod 3, s ⊆ faceStandardEdge i := by
      by_cases h0 : (0 : Fin 3) ∈ s
      · by_cases h1 : (1 : Fin 3) ∈ s
        · have h2 : (2 : Fin 3) ∉ s := by
            intro h2
            have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ s := by
              simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨h0, h1, h2⟩
            have hcard := Finset.card_le_card hsub
            have hthree : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
            rw [hthree] at hcard
            exact (by omega : ¬ (3 : ℕ) ≤ 2) (hcard.trans hsData.2)
          refine ⟨0, ?_⟩
          change s ⊆ ({0, 1} : Finset (Fin 3))
          intro j hj
          fin_cases j
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact (h2 hj).elim
        · refine ⟨2, ?_⟩
          change s ⊆ ({2, 0} : Finset (Fin 3))
          intro j hj
          fin_cases j
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact (h1 hj).elim
          · exact Finset.mem_insert_self _ _
      · refine ⟨1, ?_⟩
        change s ⊆ ({1, 2} : Finset (Fin 3))
        intro j hj
        fin_cases j
        · exact (h0 hj).elim
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨i, hsi⟩ := hsSide
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [← standard_cellCarrier_faceStandardEdge i]
    exact convexHull_mono (Set.image_mono hsi) hxs
  · intro x hx
    change x ∈ ⋃ i : ZMod 3, standardTriangleCircle.edgeSegment i at hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    rw [← standard_cellCarrier_faceStandardEdge i] at hxi
    rw [PlaneComplex.support]
    apply Set.mem_iUnion₂.mpr
    refine ⟨faceStandardEdge i, ?_, hxi⟩
    apply standardTrianglePlaneComplex.mem_oneSkeleton_simplexes.mpr
    refine ⟨faceStandardEdge_mem_simplexes i, ?_⟩
    rw [faceStandardEdge]
    calc
      ({(ZMod.finEquiv 3).symm i,
          (ZMod.finEquiv 3).symm (i + 1)} : Finset (Fin 3)).card ≤
          ({(ZMod.finEquiv 3).symm (i + 1)} : Finset (Fin 3)).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
abbrev ClosedFace (t : K.Face) := {x : K.realization // x ∈ K.faceCarrier t.1}
noncomputable def faceReindexToStandard (t : K.Face) (x : K.ClosedFace t) :
    standardTrianglePlaneComplex.toIntrinsic.realization := by
  let z : Fin 3 → ℝ := fun i => x.1.1 (K.faceVertexEquiv t i).1
  refine ⟨z, ⟨?_, ?_⟩, ⟨Finset.univ, standardTriangle_univ_mem_cells, ?_⟩⟩
  · intro i
    exact x.1.2.1.1 _
  · calc
      ∑ i, z i = ∑ v : t.1, x.1.1 v.1 :=
        (K.faceVertexEquiv t).sum_comp (fun v : t.1 => x.1.1 v.1)
      _ = ∑ v ∈ t.1, x.1.1 v := by rw [Finset.sum_coe_sort]
      _ = ∑ v, x.1.1 v :=
        Finset.sum_subset (Finset.subset_univ t.1) fun v _ hv => x.2 v hv
      _ = 1 := x.1.2.1.2
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim
noncomputable def faceReindexFromStandard (t : K.Face)
    (z : standardTrianglePlaneComplex.toIntrinsic.realization) : K.ClosedFace t := by
  let x : K.Vertex → ℝ := fun v =>
    if hv : v ∈ t.1 then z.1 ((K.faceVertexEquiv t).symm ⟨v, hv⟩) else 0
  refine ⟨⟨x, ⟨?_, ?_⟩, ⟨t.1, t.2, ?_⟩⟩, ?_⟩
  · intro v
    dsimp [x]
    split_ifs with hv
    · exact z.2.1.1 _
    · exact le_rfl
  · calc
      ∑ v, x v = ∑ v ∈ t.1, x v :=
        (Finset.sum_subset (Finset.subset_univ t.1) fun v _ hv => by
          simp [x, hv]).symm
      _ = ∑ v : t.1, z.1 ((K.faceVertexEquiv t).symm v) := by
        erw [← Finset.sum_coe_sort]
        apply Finset.sum_congr rfl
        intro v hv
        simp [x, v.2]
      _ = ∑ i : Fin 3, z.1 i :=
        (K.faceVertexEquiv t).symm.sum_comp (fun i : Fin 3 => z.1 i)
      _ = 1 := z.2.1.2
  · intro v hv
    simp [x, hv]
  · intro v hv
    simp [x, hv]
@[simp] theorem faceReindexFromStandard_toStandard (t : K.Face) (x : K.ClosedFace t) :
    K.faceReindexFromStandard t (K.faceReindexToStandard t x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ t.1
  · simp [faceReindexFromStandard, faceReindexToStandard, hv]
  · simp [faceReindexFromStandard, hv, x.2 v hv]
@[simp] theorem faceReindexToStandard_fromStandard (t : K.Face)
    (z : standardTrianglePlaneComplex.toIntrinsic.realization) :
    K.faceReindexToStandard t (K.faceReindexFromStandard t z) = z := by
  apply Subtype.ext
  funext i
  simp [faceReindexToStandard, faceReindexFromStandard]
theorem continuous_faceReindexToStandard (t : K.Face) :
    Continuous (K.faceReindexToStandard t) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_apply (K.faceVertexEquiv t i).1).comp continuous_subtype_val).comp
    continuous_subtype_val
noncomputable def faceReindexHomeomorph (t : K.Face) :
    K.ClosedFace t ≃ₜ standardTrianglePlaneComplex.toIntrinsic.realization := by
  let e : K.ClosedFace t ≃ standardTrianglePlaneComplex.toIntrinsic.realization := {
    toFun := K.faceReindexToStandard t
    invFun := K.faceReindexFromStandard t
    left_inv := K.faceReindexFromStandard_toStandard t
    right_inv := K.faceReindexToStandard_fromStandard t }
  letI : CompactSpace (K.ClosedFace t) :=
    isCompact_iff_compactSpace.mp (K.faceCarrier_closed t.1).isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (K.continuous_faceReindexToStandard t)
theorem faceReindexToStandard_mem_faceCarrier (t : K.Face) (s : Finset (Fin 3))
    (x : K.ClosedFace t) :
    K.faceReindexToStandard t x ∈ standardTrianglePlaneComplex.toIntrinsic.faceCarrier s ↔
      x.1 ∈ K.faceCarrier (s.map (K.faceVertexEmbedding t)) := by
  constructor
  · intro hz v hv
    by_cases hvt : v ∈ t.1
    · let j : Fin 3 := (K.faceVertexEquiv t).symm ⟨v, hvt⟩
      have hj : j ∉ s := by
        intro hjs
        apply hv
        apply Finset.mem_map.mpr
        refine ⟨j, hjs, ?_⟩
        exact congrArg Subtype.val ((K.faceVertexEquiv t).apply_symm_apply ⟨v, hvt⟩)
      have := hz j hj
      change x.1.1 (K.faceVertexEmbedding t j) = 0 at this
      change x.1.1 ((K.faceVertexEquiv t) ((K.faceVertexEquiv t).symm ⟨v, hvt⟩)).1 = 0 at this
      simpa only [Equiv.apply_symm_apply] using this
    · exact x.2 v hvt
  · intro hx j hj
    change x.1.1 (K.faceVertexEmbedding t j) = 0
    apply hx
    intro hmem
    obtain ⟨k, hks, hkj⟩ := Finset.mem_map.mp hmem
    have hkj' : k = j := (K.faceVertexEmbedding t).injective hkj
    exact hj (hkj' ▸ hks)
noncomputable def facePlaneHomeomorph (t : K.Face) :
    K.ClosedFace t ≃ₜ standardTrianglePlaneComplex.support :=
  (K.faceReindexHomeomorph t).trans
    (standardTrianglePlaneComplex.realizationHomeomorph
      standardTrianglePlaneComplex_pure)
noncomputable def faceCoordRestrictionAffine (t : K.Face) :
    (K.Vertex → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
  AffineMap.pi fun j =>
    (LinearMap.proj (K.faceVertexEmbedding t j)).toAffineMap
@[simp] theorem faceCoordRestrictionAffine_apply (t : K.Face)
    (x : K.Vertex → ℝ) (j : Fin 3) :
    K.faceCoordRestrictionAffine t x j =
      x (K.faceVertexEmbedding t j) := by
  rfl
noncomputable def facePlaneForwardAffine (t : K.Face) :
    (K.Vertex → ℝ) →ᵃ[ℝ] Plane :=
  standardTrianglePlaneComplex.baryEvalAffine.comp
    (K.faceCoordRestrictionAffine t)
theorem facePlaneHomeomorph_val_eq_forwardAffine (t : K.Face)
    (x : K.ClosedFace t) :
    (K.facePlaneHomeomorph t x).1 =
      K.facePlaneForwardAffine t x.1.1 := by
  change standardTrianglePlaneComplex.baryEval
      (K.faceReindexToStandard t x).1 =
    standardTrianglePlaneComplex.baryEval
      (K.faceCoordRestrictionAffine t x.1.1)
  apply congrArg standardTrianglePlaneComplex.baryEval
  funext j
  rfl
noncomputable def faceCoordExtensionAffine (t : K.Face) :
    (Fin 3 → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ) :=
  AffineMap.pi fun v =>
    if hv : v ∈ t.1 then
      (LinearMap.proj ((K.faceVertexEquiv t).symm ⟨v, hv⟩)).toAffineMap
    else
      AffineMap.const ℝ (Fin 3 → ℝ) 0
@[simp] theorem faceCoordExtensionAffine_apply_of_mem (t : K.Face)
    (z : Fin 3 → ℝ) {v : K.Vertex} (hv : v ∈ t.1) :
    K.faceCoordExtensionAffine t z v =
      z ((K.faceVertexEquiv t).symm ⟨v, hv⟩) := by
  simp [faceCoordExtensionAffine, hv]
@[simp] theorem faceCoordExtensionAffine_apply_of_notMem (t : K.Face)
    (z : Fin 3 → ℝ) {v : K.Vertex} (hv : v ∉ t.1) :
    K.faceCoordExtensionAffine t z v = 0 := by
  simp [faceCoordExtensionAffine, hv]
noncomputable def facePlaneInverseAffine (t : K.Face) :
    Plane →ᵃ[ℝ] (K.Vertex → ℝ) :=
  (K.faceCoordExtensionAffine t).comp
    (standardTrianglePlaneComplex.faceCoords standardTriangleMeshFace)
theorem facePlaneInverseAffine_standardVertex (t : K.Face) (j : Fin 3) :
    K.facePlaneInverseAffine t (standardTriangleVertex j) =
      Pi.single (K.faceVertexEmbedding t j) 1 := by
  have hc := standardTrianglePlaneComplex.faceCoords_position
    standardTriangleMeshFace (v := j) (by
      change j ∈ (Finset.univ : Finset (Fin 3))
      simp)
  rw [standardTrianglePlaneComplex_position] at hc
  funext v
  by_cases hv : v ∈ t.1
  · rw [facePlaneInverseAffine, AffineMap.comp_apply,
      K.faceCoordExtensionAffine_apply_of_mem _ _ hv, hc]
    by_cases hvj : v = K.faceVertexEmbedding t j
    · have hkj : (K.faceVertexEquiv t).symm ⟨v, hv⟩ = j := by
        apply (K.faceVertexEquiv t).injective
        rw [(K.faceVertexEquiv t).apply_symm_apply]
        apply Subtype.ext
        exact hvj
      rw [hkj, hvj]
      simp
    · have hkj : (K.faceVertexEquiv t).symm ⟨v, hv⟩ ≠ j := by
        intro h
        apply hvj
        change v = (K.faceVertexEquiv t j).1
        exact congrArg Subtype.val ((K.faceVertexEquiv t).symm_apply_eq.mp h)
      simp [hkj, hvj]
  · rw [facePlaneInverseAffine, AffineMap.comp_apply,
      K.faceCoordExtensionAffine_apply_of_notMem _ _ hv]
    have hvj : v ≠ K.faceVertexEmbedding t j := by
      intro hvj
      apply hv
      rw [hvj]
      exact (K.faceVertexEquiv t j).2
    simp [hvj]
theorem edgeFirst_faceEdge_mem_face (t : K.Face) (i : ZMod 3) :
    K.edgeFirst (K.faceEdge t i) ∈ t.1 := by
  have h := K.edgeFirst_mem (K.faceEdge t i)
  rw [K.faceEdge_val] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · simpa only [h] using K.faceVertex_mem t i
  · simpa only [h] using K.faceVertex_mem t (i + 1)
theorem edgeSecond_faceEdge_mem_face (t : K.Face) (i : ZMod 3) :
    K.edgeSecond (K.faceEdge t i) ∈ t.1 := by
  have h := K.edgeSecond_mem (K.faceEdge t i)
  rw [K.faceEdge_val] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · simpa only [h] using K.faceVertex_mem t i
  · simpa only [h] using K.faceVertex_mem t (i + 1)
noncomputable def faceEdgeFirstIndex (t : K.Face) (i : ZMod 3) : Fin 3 :=
  (K.faceVertexEquiv t).symm
    ⟨K.edgeFirst (K.faceEdge t i), K.edgeFirst_faceEdge_mem_face t i⟩
noncomputable def faceEdgeSecondIndex (t : K.Face) (i : ZMod 3) : Fin 3 :=
  (K.faceVertexEquiv t).symm
    ⟨K.edgeSecond (K.faceEdge t i), K.edgeSecond_faceEdge_mem_face t i⟩
@[simp] theorem faceVertexEmbedding_faceEdgeFirstIndex (t : K.Face) (i : ZMod 3) :
    K.faceVertexEmbedding t (K.faceEdgeFirstIndex t i) =
      K.edgeFirst (K.faceEdge t i) := by
  change ((K.faceVertexEquiv t) ((K.faceVertexEquiv t).symm _)).1 = _
  rw [(K.faceVertexEquiv t).apply_symm_apply]
@[simp] theorem faceVertexEmbedding_faceEdgeSecondIndex (t : K.Face) (i : ZMod 3) :
    K.faceVertexEmbedding t (K.faceEdgeSecondIndex t i) =
      K.edgeSecond (K.faceEdge t i) := by
  change ((K.faceVertexEquiv t) ((K.faceVertexEquiv t).symm _)).1 = _
  rw [(K.faceVertexEquiv t).apply_symm_apply]
theorem faceStandardEdge_eq_endpointIndices (t : K.Face) (i : ZMod 3) :
    faceStandardEdge i =
      {K.faceEdgeFirstIndex t i, K.faceEdgeSecondIndex t i} := by
  apply Finset.map_injective (K.faceVertexEmbedding t)
  rw [K.faceStandardEdge_map t i, Finset.map_insert, Finset.map_singleton,
    K.faceVertexEmbedding_faceEdgeFirstIndex,
    K.faceVertexEmbedding_faceEdgeSecondIndex, K.edge_eq_pair]
noncomputable def faceEdgeSourcePoint (t : K.Face) (i : ZMod 3) (r : ℝ) : Plane :=
  AffineMap.lineMap
    (standardTriangleVertex (K.faceEdgeFirstIndex t i))
    (standardTriangleVertex (K.faceEdgeSecondIndex t i)) r
theorem facePlaneInverseAffine_faceEdgeSourcePoint (t : K.Face) (i : ZMod 3) (r : ℝ) :
    K.facePlaneInverseAffine t (K.faceEdgeSourcePoint t i r) =
      (AffineMap.lineMap (k := ℝ)
        (Pi.single (K.edgeFirst (K.faceEdge t i)) (1 : ℝ) : K.Vertex → ℝ)
        (Pi.single (K.edgeSecond (K.faceEdge t i)) (1 : ℝ) : K.Vertex → ℝ)) r := by
  rw [faceEdgeSourcePoint, AffineMap.apply_lineMap,
    K.facePlaneInverseAffine_standardVertex,
    K.facePlaneInverseAffine_standardVertex,
    K.faceVertexEmbedding_faceEdgeFirstIndex,
    K.faceVertexEmbedding_faceEdgeSecondIndex]
theorem facePlaneInverseAffine_faceEdgeSourcePoint_apply_second
    (t : K.Face) (i : ZMod 3) (r : ℝ) :
    K.facePlaneInverseAffine t (K.faceEdgeSourcePoint t i r)
        (K.edgeSecond (K.faceEdge t i)) = r := by
  rw [K.facePlaneInverseAffine_faceEdgeSourcePoint]
  simp [AffineMap.lineMap_apply_module,
    K.edgeFirst_ne_edgeSecond (K.faceEdge t i)]
theorem faceEdgeSourcePoint_mem_standardEdge (t : K.Face) (i : ZMod 3)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    K.faceEdgeSourcePoint t i r ∈
      standardTrianglePlaneComplex.cellCarrier (faceStandardEdge i) := by
  rw [K.faceStandardEdge_eq_endpointIndices t i, PlaneComplex.cellCarrier]
  change AffineMap.lineMap
      (standardTriangleVertex (K.faceEdgeFirstIndex t i))
      (standardTriangleVertex (K.faceEdgeSecondIndex t i)) r ∈
    convexHull ℝ
      (standardTriangleVertex ''
        (({K.faceEdgeFirstIndex t i, K.faceEdgeSecondIndex t i} : Finset (Fin 3)) :
          Set (Fin 3)))
  rw [show standardTriangleVertex ''
      (({K.faceEdgeFirstIndex t i, K.faceEdgeSecondIndex t i} : Finset (Fin 3)) :
        Set (Fin 3)) =
      {standardTriangleVertex (K.faceEdgeFirstIndex t i),
        standardTriangleVertex (K.faceEdgeSecondIndex t i)} by
    ext p
    simp [eq_comm]]
  rw [convexHull_pair, segment_eq_image_lineMap]
  exact ⟨r, hr, rfl⟩
theorem faceEdgeSourcePoint_image_Icc (t : K.Face) (i : ZMod 3) :
    K.faceEdgeSourcePoint t i '' Set.Icc (0 : ℝ) 1 =
      standardTrianglePlaneComplex.cellCarrier (faceStandardEdge i) := by
  rw [K.faceStandardEdge_eq_endpointIndices t i, PlaneComplex.cellCarrier]
  have himage : standardTriangleVertex ''
      (({K.faceEdgeFirstIndex t i, K.faceEdgeSecondIndex t i} : Finset (Fin 3)) :
        Set (Fin 3)) =
      {standardTriangleVertex (K.faceEdgeFirstIndex t i),
        standardTriangleVertex (K.faceEdgeSecondIndex t i)} := by
    ext p
    simp [eq_comm]
  rw [himage, convexHull_pair, segment_eq_image_lineMap]
  rfl
theorem facePlaneHomeomorph_symm_val (t : K.Face)
    (p : standardTrianglePlaneComplex.support) :
    ((K.facePlaneHomeomorph t).symm p).1.1 = K.facePlaneInverseAffine t p.1 := by
  let z := (standardTrianglePlaneComplex.realizationHomeomorph
    standardTrianglePlaneComplex_pure).symm p
  have hz : z.1 = standardTrianglePlaneComplex.faceCoords
      standardTriangleMeshFace p.1 := by
    apply standardTrianglePlaneComplex.realizationHomeomorph_symm_val_eq_faceCoords
      standardTrianglePlaneComplex_pure standardTriangleMeshFace p
    change p.1 ∈ standardTrianglePlaneComplex.cellCarrier
      (Finset.univ : Finset (Fin 3))
    rw [standardTriangle_cellCarrier_univ]
    exact p.2
  change (K.faceReindexFromStandard t z).1.1 = K.facePlaneInverseAffine t p.1
  funext v
  by_cases hv : v ∈ t.1
  · simp only [faceReindexFromStandard, dif_pos hv,
      facePlaneInverseAffine, AffineMap.comp_apply,
      K.faceCoordExtensionAffine_apply_of_mem _ _ hv]
    exact congrFun hz ((K.faceVertexEquiv t).symm ⟨v, hv⟩)
  · simp [faceReindexFromStandard, facePlaneInverseAffine, hv]
theorem facePlaneHomeomorph_image_edge (t : K.Face) (i : ZMod 3) :
    (fun x : K.ClosedFace t => (K.facePlaneHomeomorph t x).1) ''
        {x : K.ClosedFace t | x.1 ∈ K.faceCarrier (K.faceEdge t i).1} =
      standardTriangleCircle.edgeSegment i := by
  let s := faceStandardEdge i
  have hs : s ∈ standardTrianglePlaneComplex.simplexes :=
    faceStandardEdge_mem_simplexes i
  have hgeom := standardTrianglePlaneComplex.realizationHomeomorph_image_faceCarrier
    standardTrianglePlaneComplex_pure hs
  rw [standard_cellCarrier_faceStandardEdge i] at hgeom
  apply Set.Subset.antisymm
  · rintro p ⟨x, hx, rfl⟩
    let z := K.faceReindexToStandard t x
    have hz : z ∈ standardTrianglePlaneComplex.toIntrinsic.faceCarrier s := by
      rw [K.faceReindexToStandard_mem_faceCarrier t s x,
        K.faceStandardEdge_map t i]
      exact hx
    rw [← hgeom]
    refine ⟨z, hz, ?_⟩
    rfl
  · intro p hp
    rw [← hgeom] at hp
    obtain ⟨z, hz, hzp⟩ := hp
    let x : K.ClosedFace t := (K.faceReindexHomeomorph t).symm z
    have hxEdge : x.1 ∈ K.faceCarrier (K.faceEdge t i).1 := by
      rw [← K.faceStandardEdge_map t i,
        ← K.faceReindexToStandard_mem_faceCarrier t s x]
      have heq : K.faceReindexToStandard t x = z := by
        change K.faceReindexHomeomorph t x = z
        exact (K.faceReindexHomeomorph t).apply_symm_apply z
      rw [heq]
      exact hz
    refine ⟨x, hxEdge, ?_⟩
    change (standardTrianglePlaneComplex.realizationHomeomorph
      standardTrianglePlaneComplex_pure (K.faceReindexHomeomorph t x)).1 = p
    simpa [x] using hzp
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

section
/- IntrinsicGraphApproximation -/
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open scoped Topology Pointwise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
noncomputable def edgeParameter (e : K.Edge) (x : K.realization)
    (hx : x ∈ K.faceCarrier e.1) : Set.Icc (0 : ℝ) 1 :=
  Classical.choose (show x ∈ Set.range (K.edgePath e) by
    rwa [K.range_edgePath e])
theorem edgePath_edgeParameter (e : K.Edge) (x : K.realization)
    (hx : x ∈ K.faceCarrier e.1) :
    K.edgePath e (K.edgeParameter e x hx) = x :=
  Classical.choose_spec (show x ∈ Set.range (K.edgePath e) by
    rwa [K.range_edgePath e])
theorem edgeParameter_eq_secondCoordinate (e : K.Edge) (x : K.realization)
    (hx : x ∈ K.faceCarrier e.1) :
    (K.edgeParameter e x hx : ℝ) = x.1 (K.edgeSecond e) := by
  have hcoord := congrArg (fun y : K.realization => y.1 (K.edgeSecond e))
    (K.edgePath_edgeParameter e x hx)
  simpa using hcoord
end IntrinsicTwoComplex
end LeanEval.Topology.ClassificationOfSurfaces.Moise

end

section
/- IntrinsicMarkedFan -/
open scoped BigOperators
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
structure EdgeMarking where
  points : Finset K.realization
  first_mem : ∀ e : K.Edge, K.edgeFirstPoint e ∈ points
  second_mem : ∀ e : K.Edge, K.edgeSecondPoint e ∈ points
noncomputable def EdgeMarking.ofFinset (P : Finset K.realization) :
    K.EdgeMarking := by
  classical
  let first : Finset K.realization :=
    (Finset.univ : Finset K.Edge).image K.edgeFirstPoint
  let second : Finset K.realization :=
    (Finset.univ : Finset K.Edge).image K.edgeSecondPoint
  exact
    { points := P ∪ first ∪ second
      first_mem := by
        intro e
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
      second_mem := by
        intro e
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩ }
theorem EdgeMarking.subset_points_ofFinset (P : Finset K.realization) :
    P ⊆ (EdgeMarking.ofFinset (K := K) P).points := by
  intro p hp
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
namespace EdgeMarking
variable {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
noncomputable def edgeMarks (e : K.Edge) : Finset K.realization := by
  classical
  exact M.points.filter fun p ↦ p ∈ K.faceCarrier e.1
theorem mem_edgeMarks_iff (e : K.Edge) (p : K.realization) :
    p ∈ M.edgeMarks e ↔ p ∈ M.points ∧ p ∈ K.faceCarrier e.1 := by
  classical
  exact Finset.mem_filter
theorem edgeFirstPoint_mem_edgeMarks (e : K.Edge) :
    K.edgeFirstPoint e ∈ M.edgeMarks e := by
  rw [M.mem_edgeMarks_iff e]
  refine ⟨M.first_mem e, ?_⟩
  rw [← K.range_edgePath e]
  exact ⟨⟨0, by simp⟩, K.edgePath_zero e⟩
theorem edgeSecondPoint_mem_edgeMarks (e : K.Edge) :
    K.edgeSecondPoint e ∈ M.edgeMarks e := by
  rw [M.mem_edgeMarks_iff e]
  refine ⟨M.second_mem e, ?_⟩
  rw [← K.range_edgePath e]
  exact ⟨⟨1, by simp⟩, K.edgePath_one e⟩
noncomputable def edgeParameterValue (_ : K.EdgeMarking)
    (e : K.Edge) (p : K.realization) : ℝ := by
  classical
  exact if hp : p ∈ K.faceCarrier e.1 then (K.edgeParameter e p hp : ℝ) else 0
theorem edgeParameterValue_eq (e : K.Edge) {p : K.realization}
    (hp : p ∈ K.faceCarrier e.1) :
    M.edgeParameterValue e p = (K.edgeParameter e p hp : ℝ) := by
  simp only [edgeParameterValue, dif_pos hp]
theorem edgeParameterValue_injOn (e : K.Edge) :
    Set.InjOn (M.edgeParameterValue e) (K.faceCarrier e.1) := by
  intro p hp q hq hpq
  have hparam :
      K.edgeParameter e p hp = K.edgeParameter e q hq := by
    apply Subtype.ext
    simpa only [M.edgeParameterValue_eq e hp,
      M.edgeParameterValue_eq e hq] using hpq
  calc
    p = K.edgePath e (K.edgeParameter e p hp) :=
      (K.edgePath_edgeParameter e p hp).symm
    _ = K.edgePath e (K.edgeParameter e q hq) := congrArg _ hparam
    _ = q := K.edgePath_edgeParameter e q hq
abbrev EdgeMark (e : K.Edge) := {p // p ∈ M.edgeMarks e}
noncomputable def edgeMarkParameter (e : K.Edge) (p : M.EdgeMark e) : ℝ :=
  M.edgeParameterValue e p.1
theorem edgeMarkParameter_injective (e : K.Edge) :
    Function.Injective (M.edgeMarkParameter e) := by
  intro p q hpq
  have hp : p.1 ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e p.1).mp p.2).2
  have hq : q.1 ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e q.1).mp q.2).2
  have hparam :
      K.edgeParameter e p.1 hp = K.edgeParameter e q.1 hq := by
    apply Subtype.ext
    simpa only [edgeMarkParameter, M.edgeParameterValue_eq e hp,
      M.edgeParameterValue_eq e hq] using hpq
  apply Subtype.ext
  calc
    p.1 = K.edgePath e (K.edgeParameter e p.1 hp) :=
      (K.edgePath_edgeParameter e p.1 hp).symm
    _ = K.edgePath e (K.edgeParameter e q.1 hq) := congrArg _ hparam
    _ = q.1 := K.edgePath_edgeParameter e q.1 hq
def edgeMarkLE (e : K.Edge) (p q : M.EdgeMark e) : Prop :=
  M.edgeMarkParameter e p ≤ M.edgeMarkParameter e q
noncomputable instance edgeMarkLEDecidable (e : K.Edge) :
    DecidableRel (M.edgeMarkLE e) :=
  fun p q ↦ inferInstanceAs
    (Decidable (M.edgeMarkParameter e p ≤ M.edgeMarkParameter e q))
instance edgeMarkLE_total (e : K.Edge) :
    Std.Total (M.edgeMarkLE e) :=
  ⟨fun p q ↦ le_total (M.edgeMarkParameter e p) (M.edgeMarkParameter e q)⟩
instance edgeMarkLE_antisymm (e : K.Edge) :
    Std.Antisymm (M.edgeMarkLE e) :=
  ⟨fun _ _ hpq hqp ↦ M.edgeMarkParameter_injective e (le_antisymm hpq hqp)⟩
instance edgeMarkLE_isTrans (e : K.Edge) :
    IsTrans (M.EdgeMark e) (M.edgeMarkLE e) :=
  ⟨fun _ _ _ hpq hqr ↦ hpq.trans hqr⟩
noncomputable def edgeMarkList (e : K.Edge) : List K.realization := by
  classical
  exact ((M.edgeMarks e).attach.sort (M.edgeMarkLE e)).map Subtype.val
theorem mem_edgeMarkList_iff (e : K.Edge) (p : K.realization) :
    p ∈ M.edgeMarkList e ↔ p ∈ M.edgeMarks e := by
  classical
  simp only [edgeMarkList, List.mem_map, Finset.mem_sort,
    Finset.mem_attach]
  constructor
  · rintro ⟨q, -, rfl⟩
    exact q.2
  · intro hp
    exact ⟨⟨p, hp⟩, trivial, rfl⟩
theorem edgeMarkList_nodup (e : K.Edge) :
    (M.edgeMarkList e).Nodup := by
  classical
  unfold edgeMarkList
  exact (Finset.sort_nodup _ (M.edgeMarkLE e)).map Subtype.val_injective
theorem edgeMarkList_pairwise_parameter_le (e : K.Edge) :
    (M.edgeMarkList e).Pairwise fun p q ↦
      M.edgeParameterValue e p ≤ M.edgeParameterValue e q := by
  classical
  unfold edgeMarkList
  simp only [List.pairwise_map]
  apply (Finset.pairwise_sort (M.edgeMarks e).attach (M.edgeMarkLE e)).imp
  intro p q hpq
  exact hpq
theorem edgeFirstPoint_ne_edgeSecondPoint (e : K.Edge) :
    K.edgeFirstPoint e ≠ K.edgeSecondPoint e := by
  intro h
  have hcoord := congrArg
    (fun p : K.realization ↦ p.1 (K.edgeFirst e)) h
  simp [edgeFirstPoint, edgeSecondPoint, edgeVertexPoint,
    K.edgeFirst_ne_edgeSecond e] at hcoord
theorem two_le_edgeMarks_card (e : K.Edge) :
    2 ≤ (M.edgeMarks e).card := by
  rw [Nat.succ_le_iff]
  apply Finset.one_lt_card.mpr
  exact ⟨K.edgeFirstPoint e, M.edgeFirstPoint_mem_edgeMarks e,
    K.edgeSecondPoint e, M.edgeSecondPoint_mem_edgeMarks e,
    edgeFirstPoint_ne_edgeSecondPoint e⟩
theorem two_le_edgeMarkList_length (e : K.Edge) :
    2 ≤ (M.edgeMarkList e).length := by
  rw [← List.toFinset_card_of_nodup (M.edgeMarkList_nodup e)]
  rw [show (M.edgeMarkList e).toFinset = M.edgeMarks e by
    ext p
    simp only [List.mem_toFinset, M.mem_edgeMarkList_iff e]]
  exact M.two_le_edgeMarks_card e
@[simp] theorem edgeParameter_edgeFirstPoint (e : K.Edge) :
    M.edgeParameterValue e (K.edgeFirstPoint e) = 0 := by
  rw [M.edgeParameterValue_eq e
    ((M.mem_edgeMarks_iff e _).mp (M.edgeFirstPoint_mem_edgeMarks e)).2,
    K.edgeParameter_eq_secondCoordinate]
  simp [edgeFirstPoint, edgeVertexPoint, K.edgeFirst_ne_edgeSecond e]
@[simp] theorem edgeParameter_edgeSecondPoint (e : K.Edge) :
    M.edgeParameterValue e (K.edgeSecondPoint e) = 1 := by
  rw [M.edgeParameterValue_eq e
    ((M.mem_edgeMarks_iff e _).mp (M.edgeSecondPoint_mem_edgeMarks e)).2,
    K.edgeParameter_eq_secondCoordinate]
  simp [edgeSecondPoint, edgeVertexPoint]
theorem edgeParameterValue_mem_Icc (e : K.Edge) {p : K.realization}
    (hp : p ∈ K.faceCarrier e.1) :
    M.edgeParameterValue e p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [M.edgeParameterValue_eq e hp]
  exact (K.edgeParameter e p hp).2
theorem edgeMarkList_first_parameter (e : K.Edge) :
    M.edgeParameterValue e
      ((M.edgeMarkList e).get ⟨0, by
        have := M.two_le_edgeMarkList_length e
        omega⟩) = 0 := by
  let L := M.edgeMarkList e
  let first : Fin L.length := ⟨0, by
    dsimp only [L]
    have := M.two_le_edgeMarkList_length e
    omega⟩
  have hfirstEdge : L.get first ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e _).mp
      ((M.mem_edgeMarkList_iff e _).mp (List.get_mem L first))).2
  have hnonneg := (M.edgeParameterValue_mem_Icc e hfirstEdge).1
  have hcornerL : K.edgeFirstPoint e ∈ L :=
    (M.mem_edgeMarkList_iff e _).mpr (M.edgeFirstPoint_mem_edgeMarks e)
  obtain ⟨k, hk⟩ := List.get_of_mem hcornerL
  have hle : M.edgeParameterValue e (L.get first) ≤ 0 := by
    by_cases hkfirst : k = first
    · subst k
      simpa only [L, first, hk] using
        M.edgeParameter_edgeFirstPoint e |>.le
    · have hlt : first < k := by
        have hk0 : k.1 ≠ 0 := by
          intro hk0
          apply hkfirst
          apply Fin.ext
          simpa only [first] using hk0
        change 0 < k.1
        omega
      have h := (M.edgeMarkList_pairwise_parameter_le e).rel_get_of_lt hlt
      rw [hk, M.edgeParameter_edgeFirstPoint e] at h
      exact h
  exact le_antisymm hle hnonneg
theorem edgeMarkList_last_parameter (e : K.Edge) :
    M.edgeParameterValue e
      ((M.edgeMarkList e).get
        ⟨(M.edgeMarkList e).length - 1, by
          have := M.two_le_edgeMarkList_length e
          omega⟩) = 1 := by
  let L := M.edgeMarkList e
  let last : Fin L.length := ⟨L.length - 1, by
    dsimp only [L]
    have := M.two_le_edgeMarkList_length e
    omega⟩
  have hlastEdge : L.get last ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e _).mp
      ((M.mem_edgeMarkList_iff e _).mp (List.get_mem L last))).2
  have hupper := (M.edgeParameterValue_mem_Icc e hlastEdge).2
  have hcornerL : K.edgeSecondPoint e ∈ L :=
    (M.mem_edgeMarkList_iff e _).mpr (M.edgeSecondPoint_mem_edgeMarks e)
  obtain ⟨k, hk⟩ := List.get_of_mem hcornerL
  have hle : 1 ≤ M.edgeParameterValue e (L.get last) := by
    by_cases hklast : k = last
    · subst k
      simpa only [L, last, hk] using
        M.edgeParameter_edgeSecondPoint e |>.ge
    · have hlt : k < last := by
        have hkne : k.1 ≠ L.length - 1 := by
          intro hkne
          apply hklast
          apply Fin.ext
          simpa only [last] using hkne
        change k.1 < L.length - 1
        omega
      have h := (M.edgeMarkList_pairwise_parameter_le e).rel_get_of_lt hlt
      rw [hk, M.edgeParameter_edgeSecondPoint e] at h
      exact h
  exact le_antisymm hupper hle
abbrev EdgeInterval (e : K.Edge) := Fin ((M.edgeMarkList e).length - 1)
noncomputable def edgeIntervalFirst (e : K.Edge) (j : M.EdgeInterval e) :
    K.realization :=
  (M.edgeMarkList e).get ⟨j.1, by
    have := j.2
    omega⟩
noncomputable def edgeIntervalSecond (e : K.Edge) (j : M.EdgeInterval e) :
    K.realization :=
  (M.edgeMarkList e).get ⟨j.1 + 1, by
    have := j.2
    omega⟩
theorem edgeIntervalFirst_mem_edgeMarks (e : K.Edge)
    (j : M.EdgeInterval e) :
    M.edgeIntervalFirst e j ∈ M.edgeMarks e := by
  rw [← M.mem_edgeMarkList_iff e]
  exact List.get_mem _ _
theorem edgeIntervalSecond_mem_edgeMarks (e : K.Edge)
    (j : M.EdgeInterval e) :
    M.edgeIntervalSecond e j ∈ M.edgeMarks e := by
  rw [← M.mem_edgeMarkList_iff e]
  exact List.get_mem _ _
theorem edgeIntervalFirst_mem_faceCarrier (e : K.Edge)
    (j : M.EdgeInterval e) :
    M.edgeIntervalFirst e j ∈ K.faceCarrier e.1 :=
  ((M.mem_edgeMarks_iff e _).mp
    (M.edgeIntervalFirst_mem_edgeMarks e j)).2
theorem edgeIntervalSecond_mem_faceCarrier (e : K.Edge)
    (j : M.EdgeInterval e) :
    M.edgeIntervalSecond e j ∈ K.faceCarrier e.1 :=
  ((M.mem_edgeMarks_iff e _).mp
    (M.edgeIntervalSecond_mem_edgeMarks e j)).2
theorem edgeIntervalFirst_ne_second (e : K.Edge)
    (j : M.EdgeInterval e) :
    M.edgeIntervalFirst e j ≠ M.edgeIntervalSecond e j := by
  intro h
  have hn := M.edgeMarkList_nodup e
  have hij := hn.injective_get h
  have hval := congrArg Fin.val hij
  simp only at hval
  omega
theorem edgeInterval_parameter_lt (e : K.Edge)
    (j : M.EdgeInterval e) :
    M.edgeParameterValue e (M.edgeIntervalFirst e j) <
      M.edgeParameterValue e (M.edgeIntervalSecond e j) := by
  have hle :
      M.edgeParameterValue e (M.edgeIntervalFirst e j) ≤
        M.edgeParameterValue e (M.edgeIntervalSecond e j) := by
    let a : Fin (M.edgeMarkList e).length := ⟨j.1, by omega⟩
    let b : Fin (M.edgeMarkList e).length := ⟨j.1 + 1, by omega⟩
    exact (M.edgeMarkList_pairwise_parameter_le e).rel_get_of_lt
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
  exact lt_of_le_of_ne hle fun hEq ↦
    M.edgeIntervalFirst_ne_second e j
      (M.edgeParameterValue_injOn e
        ((M.mem_edgeMarks_iff e _).mp
          (M.edgeIntervalFirst_mem_edgeMarks e j)).2
        ((M.mem_edgeMarks_iff e _).mp
          (M.edgeIntervalSecond_mem_edgeMarks e j)).2 hEq)
theorem edgeIntervalSecond_parameter_le_first_of_lt (e : K.Edge)
    (a b : M.EdgeInterval e) (hab : a.1 < b.1) :
    M.edgeParameterValue e (M.edgeIntervalSecond e a) ≤
      M.edgeParameterValue e (M.edgeIntervalFirst e b) := by
  let L := M.edgeMarkList e
  let ka : Fin L.length := ⟨a.1 + 1, by
    have ha := a.2
    dsimp only [L]
    omega⟩
  let kb : Fin L.length := ⟨b.1, by
    have hb := b.2
    dsimp only [L]
    omega⟩
  have hle : ka ≤ kb := by
    change a.1 + 1 ≤ b.1
    omega
  rcases hle.eq_or_lt with heq | hlt
  · change M.edgeParameterValue e (L.get ka) ≤
      M.edgeParameterValue e (L.get kb)
    rw [heq]
  · have hp := (M.edgeMarkList_pairwise_parameter_le e).rel_get_of_lt hlt
    simpa only [edgeIntervalSecond, edgeIntervalFirst, L, ka, kb] using hp
theorem edgeInterval_eq_of_parameter_mem_Ioo (e : K.Edge)
    (a b : M.EdgeInterval e) {z : ℝ}
    (ha : z ∈ Set.Ioo
      (M.edgeParameterValue e (M.edgeIntervalFirst e a))
      (M.edgeParameterValue e (M.edgeIntervalSecond e a)))
    (hb : z ∈ Set.Ioo
      (M.edgeParameterValue e (M.edgeIntervalFirst e b))
      (M.edgeParameterValue e (M.edgeIntervalSecond e b))) :
    a = b := by
  apply Fin.ext
  rcases lt_trichotomy a.1 b.1 with hab | hab | hba
  · have hsep := M.edgeIntervalSecond_parameter_le_first_of_lt e a b hab
    exact False.elim ((not_lt_of_ge (ha.2.trans_le hsep).le) hb.1)
  · exact hab
  · have hsep := M.edgeIntervalSecond_parameter_le_first_of_lt e b a hba
    exact False.elim ((not_lt_of_ge (hb.2.trans_le hsep).le) ha.1)
theorem edgeInterval_endpoints_eq_of_edge_eq_of_parameter_mem_Ioo
    {e d : K.Edge} (hed : e = d)
    (a : M.EdgeInterval e) (b : M.EdgeInterval d) {z : ℝ}
    (ha : z ∈ Set.Ioo
      (M.edgeParameterValue e (M.edgeIntervalFirst e a))
      (M.edgeParameterValue e (M.edgeIntervalSecond e a)))
    (hb : z ∈ Set.Ioo
      (M.edgeParameterValue d (M.edgeIntervalFirst d b))
      (M.edgeParameterValue d (M.edgeIntervalSecond d b))) :
    M.edgeIntervalFirst e a = M.edgeIntervalFirst d b ∧
      M.edgeIntervalSecond e a = M.edgeIntervalSecond d b := by
  subst d
  have hab := M.edgeInterval_eq_of_parameter_mem_Ioo e a b ha hb
  subst b
  exact ⟨rfl, rfl⟩
theorem exists_edgeInterval_containing (e : K.Edge) (p : K.realization)
    (hp : p ∈ K.faceCarrier e.1) :
    ∃ j : M.EdgeInterval e,
      M.edgeParameterValue e (M.edgeIntervalFirst e j) ≤
        M.edgeParameterValue e p ∧
      M.edgeParameterValue e p ≤
        M.edgeParameterValue e (M.edgeIntervalSecond e j) := by
  let L := M.edgeMarkList e
  have hlength : 2 ≤ L.length := M.two_le_edgeMarkList_length e
  have hfirst :
      M.edgeParameterValue e (L.get ⟨0, by omega⟩) ≤
        M.edgeParameterValue e p := by
    rw [M.edgeMarkList_first_parameter e]
    exact (M.edgeParameterValue_mem_Icc e hp).1
  have hlast :
      M.edgeParameterValue e p ≤
        M.edgeParameterValue e (L.get ⟨L.length - 1, by omega⟩) := by
    rw [M.edgeMarkList_last_parameter e]
    exact (M.edgeParameterValue_mem_Icc e hp).2
  exact exists_adjacent_get_of_pairwise_le
    (r := M.edgeParameterValue e p) L (M.edgeParameterValue e)
    hlength (M.edgeMarkList_pairwise_parameter_le e) hfirst hlast
theorem not_edgeMark_parameter_mem_Ioo (e : K.Edge)
    (j : M.EdgeInterval e) {p : K.realization} (hp : p ∈ M.edgeMarks e) :
    ¬M.edgeParameterValue e p ∈ Set.Ioo
      (M.edgeParameterValue e (M.edgeIntervalFirst e j))
      (M.edgeParameterValue e (M.edgeIntervalSecond e j)) := by
  intro hpOpen
  have hpList : p ∈ M.edgeMarkList e :=
    (M.mem_edgeMarkList_iff e p).mpr hp
  obtain ⟨k, hk⟩ := List.get_of_mem hpList
  by_cases hkLeft : k.1 ≤ j.1
  · let a : Fin (M.edgeMarkList e).length := ⟨j.1, by omega⟩
    have hka : k ≤ a := hkLeft
    have hparam :
        M.edgeParameterValue e (M.edgeMarkList e |>.get k) ≤
          M.edgeParameterValue e (M.edgeMarkList e |>.get a) := by
      rcases hka.eq_or_lt with hEq | hLt
      · exact le_of_eq
          (congrArg
            (fun i : Fin (M.edgeMarkList e).length ↦
              M.edgeParameterValue e ((M.edgeMarkList e).get i)) hEq)
      · exact (M.edgeMarkList_pairwise_parameter_le e).rel_get_of_lt hLt
    rw [hk] at hparam
    exact (not_lt_of_ge hparam) hpOpen.1
  · have hjk : j.1 + 1 ≤ k.1 := by omega
    let b : Fin (M.edgeMarkList e).length := ⟨j.1 + 1, by omega⟩
    have hbk : b ≤ k := hjk
    have hparam :
        M.edgeParameterValue e (M.edgeMarkList e |>.get b) ≤
          M.edgeParameterValue e (M.edgeMarkList e |>.get k) := by
      rcases hbk.eq_or_lt with hEq | hLt
      · exact le_of_eq
          (congrArg
            (fun i : Fin (M.edgeMarkList e).length ↦
              M.edgeParameterValue e ((M.edgeMarkList e).get i)) hEq)
      · exact (M.edgeMarkList_pairwise_parameter_le e).rel_get_of_lt hLt
    rw [hk] at hparam
    exact (not_lt_of_ge hparam) hpOpen.2
end EdgeMarking
noncomputable def faceCenter (t : K.Face) : K.realization :=
  K.faceStandardMap t (K.faceCenterSimplex t)
theorem faceCenter_mem_faceCarrier (t : K.Face) :
    K.faceCenter t ∈ K.faceCarrier t.1 := by
  intro v hv
  rw [faceCenter, K.faceStandardMap_val,
    extendFaceCoordinates_of_notMem t.1 _ hv]
theorem faceCenter_coordinate (t : K.Face) {v : K.Vertex} (hv : v ∈ t.1) :
    (K.faceCenter t).1 v = 1 / 3 := by
  rw [faceCenter, K.faceStandardMap_val,
    extendFaceCoordinates_of_mem t.1 _ hv]
  rfl
theorem intrinsicFaceVertex_add_two_not_mem_faceEdge (t : K.Face) (i : ZMod 3) :
    K.faceVertex t (i + 2) ∉ (K.faceEdge t i).1 := by
  rw [K.faceEdge_val]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · exact (K.faceVertex_ne_add_two t i).symm
  · have h := K.faceVertex_ne_next t (i + 1)
    simpa only [add_assoc, show (1 : ZMod 3) + 1 = 2 by decide] using h.symm
theorem faceCenter_ne_mem_faceEdge (t : K.Face) (i : ZMod 3)
    {p : K.realization} (hp : p ∈ K.faceCarrier (K.faceEdge t i).1) :
    K.faceCenter t ≠ p := by
  intro h
  have hcoord := congrArg
    (fun q : K.realization ↦ q.1 (K.faceVertex t (i + 2))) h
  have hzero :
      p.1 (K.faceVertex t (i + 2)) = 0 :=
    hp _ (K.intrinsicFaceVertex_add_two_not_mem_faceEdge t i)
  rw [K.faceCenter_coordinate t (K.faceVertex_mem t (i + 2)), hzero] at hcoord
  norm_num at hcoord
namespace EdgeMarking
variable {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
abbrev FanFace :=
  Σ t : K.Face, Σ i : ZMod 3, M.EdgeInterval (K.faceEdge t i)
noncomputable def fanFaceVertices (f : M.FanFace) : Finset K.realization :=
  {K.faceCenter f.1,
    M.edgeIntervalFirst (K.faceEdge f.1 f.2.1) f.2.2,
    M.edgeIntervalSecond (K.faceEdge f.1 f.2.1) f.2.2}
theorem fanFaceVertices_card (f : M.FanFace) :
    (M.fanFaceVertices f).card = 3 := by
  let e := K.faceEdge f.1 f.2.1
  have hfirstEdge :
      M.edgeIntervalFirst e f.2.2 ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e _).mp
      (M.edgeIntervalFirst_mem_edgeMarks e f.2.2)).2
  have hsecondEdge :
      M.edgeIntervalSecond e f.2.2 ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e _).mp
      (M.edgeIntervalSecond_mem_edgeMarks e f.2.2)).2
  have hcfirst :
      K.faceCenter f.1 ≠ M.edgeIntervalFirst e f.2.2 :=
    K.faceCenter_ne_mem_faceEdge f.1 f.2.1 hfirstEdge
  have hcsecond :
      K.faceCenter f.1 ≠ M.edgeIntervalSecond e f.2.2 :=
    K.faceCenter_ne_mem_faceEdge f.1 f.2.1 hsecondEdge
  have hfirstSecond :
      M.edgeIntervalFirst e f.2.2 ≠ M.edgeIntervalSecond e f.2.2 :=
    M.edgeIntervalFirst_ne_second e f.2.2
  simp [fanFaceVertices, e, hcfirst, hcsecond, hfirstSecond]
theorem eq_fanBase_of_card_two_of_subset_of_center_notMem
    (f : M.FanFace) {e : Finset K.realization}
    (hecard : e.card = 2) (hef : e ⊆ M.fanFaceVertices f)
    (hcenter : K.faceCenter f.1 ∉ e) :
    e =
      {M.edgeIntervalFirst (K.faceEdge f.1 f.2.1) f.2.2,
        M.edgeIntervalSecond (K.faceEdge f.1 f.2.1) f.2.2} := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have hp' := hef hp
    simp only [fanFaceVertices, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with hp' | hp' | hp'
    · exact False.elim (hcenter (hp' ▸ hp))
    · simp [hp']
    · simp [hp']
  · rw [hecard]
    simp [M.edgeIntervalFirst_ne_second
      (K.faceEdge f.1 f.2.1) f.2.2]
theorem fanVertex_mem_faceCarrier (f : M.FanFace) {p : K.realization}
    (hp : p ∈ M.fanFaceVertices f) :
    p ∈ K.faceCarrier f.1.1 := by
  simp only [fanFaceVertices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact K.faceCenter_mem_faceCarrier f.1
  · have hpEdge :
        M.edgeIntervalFirst (K.faceEdge f.1 f.2.1) f.2.2 ∈
          K.faceCarrier (K.faceEdge f.1 f.2.1).1 :=
      ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
        (M.edgeIntervalFirst_mem_edgeMarks
          (K.faceEdge f.1 f.2.1) f.2.2)).2
    intro v hvt
    exact hpEdge v fun hve ↦
      hvt (K.faceEdge_subset_face f.1 f.2.1 hve)
  · have hpEdge :
        M.edgeIntervalSecond (K.faceEdge f.1 f.2.1) f.2.2 ∈
          K.faceCarrier (K.faceEdge f.1 f.2.1).1 :=
      ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
        (M.edgeIntervalSecond_mem_edgeMarks
          (K.faceEdge f.1 f.2.1) f.2.2)).2
    intro v hvt
    exact hpEdge v fun hve ↦
      hvt (K.faceEdge_subset_face f.1 f.2.1 hve)
noncomputable def fanCenterVertex (f : M.FanFace) :
    {p // p ∈ M.fanFaceVertices f} :=
  ⟨K.faceCenter f.1, by simp [fanFaceVertices]⟩
noncomputable def fanFirstVertex (f : M.FanFace) :
    {p // p ∈ M.fanFaceVertices f} :=
  ⟨M.edgeIntervalFirst (K.faceEdge f.1 f.2.1) f.2.2, by
    simp [fanFaceVertices]⟩
noncomputable def fanSecondVertex (f : M.FanFace) :
    {p // p ∈ M.fanFaceVertices f} :=
  ⟨M.edgeIntervalSecond (K.faceEdge f.1 f.2.1) f.2.2, by
    simp [fanFaceVertices]⟩
theorem fanVertex_univ (f : M.FanFace) :
    (Finset.univ : Finset {p // p ∈ M.fanFaceVertices f}) =
      {M.fanCenterVertex f, M.fanFirstVertex f, M.fanSecondVertex f} := by
  classical
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hp := p.2
  simp only [fanFaceVertices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · exact Or.inl (Subtype.ext hp)
  · exact Or.inr (Or.inl (Subtype.ext hp))
  · exact Or.inr (Or.inr (Subtype.ext hp))
theorem fanCenterVertex_ne_first (f : M.FanFace) :
    M.fanCenterVertex f ≠ M.fanFirstVertex f := by
  intro h
  have hpEdge :
      M.edgeIntervalFirst (K.faceEdge f.1 f.2.1) f.2.2 ∈
        K.faceCarrier (K.faceEdge f.1 f.2.1).1 :=
    ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
      (M.edgeIntervalFirst_mem_edgeMarks
        (K.faceEdge f.1 f.2.1) f.2.2)).2
  exact K.faceCenter_ne_mem_faceEdge f.1 f.2.1 hpEdge
    (congrArg Subtype.val h)
theorem fanCenterVertex_ne_second (f : M.FanFace) :
    M.fanCenterVertex f ≠ M.fanSecondVertex f := by
  intro h
  have hpEdge :
      M.edgeIntervalSecond (K.faceEdge f.1 f.2.1) f.2.2 ∈
        K.faceCarrier (K.faceEdge f.1 f.2.1).1 :=
    ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
      (M.edgeIntervalSecond_mem_edgeMarks
        (K.faceEdge f.1 f.2.1) f.2.2)).2
  exact K.faceCenter_ne_mem_faceEdge f.1 f.2.1 hpEdge
    (congrArg Subtype.val h)
theorem fanFirstVertex_ne_second (f : M.FanFace) :
    M.fanFirstVertex f ≠ M.fanSecondVertex f := by
  intro h
  exact M.edgeIntervalFirst_ne_second
    (K.faceEdge f.1 f.2.1) f.2.2 (congrArg Subtype.val h)
noncomputable def fanFaceMap (f : M.FanFace) :
    stdSimplex ℝ {p // p ∈ M.fanFaceVertices f} → K.realization := by
  classical
  intro x
  let z : K.Vertex → ℝ := fun v ↦
    ∑ p, x p * p.1.1 v
  refine ⟨z, ⟨?_, ?_⟩, ⟨f.1.1, f.1.2, ?_⟩⟩
  · intro v
    dsimp only [z]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (x.2.1 p) (p.1.2.1.1 v)
  · dsimp only [z]
    calc
      ∑ v, ∑ p, x p * p.1.1 v =
          ∑ p, ∑ v, x p * p.1.1 v := Finset.sum_comm
      _ = ∑ p, x p * ∑ v, p.1.1 v := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
      _ = ∑ p, x p := by
        apply Finset.sum_congr rfl
        intro p _
        rw [p.1.2.1.2, mul_one]
      _ = 1 := x.2.2
  · intro v hv
    dsimp only [z]
    apply Finset.sum_eq_zero
    intro p _
    rw [M.fanVertex_mem_faceCarrier f p.2 v hv, mul_zero]
theorem fanFaceMap_mem_faceCarrier (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}) :
    M.fanFaceMap f x ∈ K.faceCarrier f.1.1 := by
  classical
  intro v hv
  change (∑ p, x p * p.1.1 v) = 0
  apply Finset.sum_eq_zero
  intro p _
  rw [M.fanVertex_mem_faceCarrier f p.2 v hv, mul_zero]
theorem fanFaceMap_vertex (f : M.FanFace)
    (p : {p // p ∈ M.fanFaceVertices f}) :
    M.fanFaceMap f (stdSimplex.vertex p) = p.1 := by
  classical
  apply Subtype.ext
  funext v
  change (∑ q, (stdSimplex.vertex p :
      stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}) q * q.1.1 v) = p.1.1 v
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [hqp]
  · simp
theorem continuous_fanFaceMap (f : M.FanFace) :
    Continuous (M.fanFaceMap f) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  apply continuous_finsetSum
  intro p _
  exact ((continuous_apply p).comp continuous_subtype_val).mul continuous_const
theorem fanWeights_sum (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}) :
    x.1 (M.fanCenterVertex f) +
        x.1 (M.fanFirstVertex f) +
      x.1 (M.fanSecondVertex f) = 1 := by
  classical
  let c := M.fanCenterVertex f
  let p := M.fanFirstVertex f
  let q := M.fanSecondVertex f
  have hcNot : c ∉ ({p, q} : Finset _) := by
    simp [c, p, q, M.fanCenterVertex_ne_first f,
      M.fanCenterVertex_ne_second f]
  have hpNot : p ∉ ({q} : Finset _) := by
    simp [p, q, M.fanFirstVertex_ne_second f]
  have hsum := x.2.2
  rw [M.fanVertex_univ f, Finset.sum_insert hcNot,
    Finset.sum_insert hpNot, Finset.sum_singleton] at hsum
  simpa only [add_assoc] using hsum
noncomputable def fanBaseSimplexPath (f : M.FanFace)
    (r : Set.Icc (0 : ℝ) 1) :
    stdSimplex ℝ {p // p ∈ M.fanFaceVertices f} := by
  let a := M.fanFirstVertex f
  let b := M.fanSecondVertex f
  let x := AffineMap.lineMap
    (stdSimplex.vertex a :
      {p // p ∈ M.fanFaceVertices f} → ℝ)
    (stdSimplex.vertex b :
      {p // p ∈ M.fanFaceVertices f} → ℝ) r.1
  exact ⟨x, (convex_stdSimplex ℝ _).lineMap_mem
    (stdSimplex.vertex a).2 (stdSimplex.vertex b).2 r.2⟩
@[simp] theorem fanBaseSimplexPath_apply_first (f : M.FanFace)
    (r : Set.Icc (0 : ℝ) 1) :
    M.fanBaseSimplexPath f r (M.fanFirstVertex f) = 1 - r.1 := by
  let a := M.fanFirstVertex f
  let b := M.fanSecondVertex f
  have hab : a ≠ b := M.fanFirstVertex_ne_second f
  change (M.fanBaseSimplexPath f r).1 a = 1 - r.1
  dsimp only [fanBaseSimplexPath]
  rw [AffineMap.lineMap_apply_module]
  simp [a, b, hab]
@[simp] theorem fanBaseSimplexPath_apply_second (f : M.FanFace)
    (r : Set.Icc (0 : ℝ) 1) :
    M.fanBaseSimplexPath f r (M.fanSecondVertex f) = r.1 := by
  let a := M.fanFirstVertex f
  let b := M.fanSecondVertex f
  have hab : a ≠ b := M.fanFirstVertex_ne_second f
  change (M.fanBaseSimplexPath f r).1 b = r.1
  dsimp only [fanBaseSimplexPath]
  rw [AffineMap.lineMap_apply_module]
  simp [a, b, hab]
@[simp] theorem fanBaseSimplexPath_apply_center (f : M.FanFace)
    (r : Set.Icc (0 : ℝ) 1) :
    M.fanBaseSimplexPath f r (M.fanCenterVertex f) = 0 := by
  let a := M.fanFirstVertex f
  let b := M.fanSecondVertex f
  let c := M.fanCenterVertex f
  have hca : c ≠ a := M.fanCenterVertex_ne_first f
  have hcb : c ≠ b := M.fanCenterVertex_ne_second f
  change (M.fanBaseSimplexPath f r).1 c = 0
  dsimp only [fanBaseSimplexPath]
  rw [AffineMap.lineMap_apply_module]
  simp [a, b, c, hca, hcb]
noncomputable def fanSimplexLineMap (f : M.FanFace)
    (x y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (r : Set.Icc (0 : ℝ) 1) :
    stdSimplex ℝ {p // p ∈ M.fanFaceVertices f} :=
  ⟨AffineMap.lineMap x.1 y.1 r.1,
    (convex_stdSimplex ℝ _).lineMap_mem x.2 y.2 r.2⟩
theorem fanFaceMap_simplexLineMap (f : M.FanFace)
    (x y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (r : Set.Icc (0 : ℝ) 1) :
    (M.fanFaceMap f (M.fanSimplexLineMap f x y r)).1 =
      AffineMap.lineMap (M.fanFaceMap f x).1
        (M.fanFaceMap f y).1 r.1 := by
  classical
  funext v
  simp only [fanFaceMap, fanSimplexLineMap,
    AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ p, (((1 - r.1) • x.1 + r.1 • y.1) p) * p.1.1 v) =
    (1 - r.1) * ∑ p, x p * p.1.1 v +
      r.1 * ∑ p, y p * p.1.1 v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ p, ((1 - r.1) * x p + r.1 * y p) * p.1.1 v) =
        ∑ p, ((1 - r.1) * (x p * p.1.1 v) +
          r.1 * (y p * p.1.1 v)) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
noncomputable def fanBasePath (f : M.FanFace) :
    Set.Icc (0 : ℝ) 1 → K.realization :=
  M.fanFaceMap f ∘ M.fanBaseSimplexPath f
theorem fanFaceMap_mem_baseEdge_of_center_eq_zero
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0) :
    M.fanFaceMap f x ∈ K.faceCarrier (K.faceEdge f.1 f.2.1).1 := by
  classical
  let c := M.fanCenterVertex f
  let p := M.fanFirstVertex f
  let q := M.fanSecondVertex f
  have hcNot : c ∉ ({p, q} : Finset _) := by
    simp [c, p, q, M.fanCenterVertex_ne_first f,
      M.fanCenterVertex_ne_second f]
  have hpNot : p ∉ ({q} : Finset _) := by
    simp [p, q, M.fanFirstVertex_ne_second f]
  have hpEdge :
      p.1 ∈ K.faceCarrier (K.faceEdge f.1 f.2.1).1 := by
    exact ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
      (M.edgeIntervalFirst_mem_edgeMarks
        (K.faceEdge f.1 f.2.1) f.2.2)).2
  have hqEdge :
      q.1 ∈ K.faceCarrier (K.faceEdge f.1 f.2.1).1 := by
    exact ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
      (M.edgeIntervalSecond_mem_edgeMarks
        (K.faceEdge f.1 f.2.1) f.2.2)).2
  intro v hv
  change (∑ z, x z * z.1.1 v) = 0
  rw [M.fanVertex_univ f, Finset.sum_insert hcNot,
    Finset.sum_insert hpNot, Finset.sum_singleton]
  change x c * c.1.1 v + (x p * p.1.1 v + x q * q.1.1 v) = 0
  rw [show x c = 0 from hxCenter, hpEdge v hv, hqEdge v hv]
  ring
theorem fanBasePath_mem_baseEdge (f : M.FanFace)
    (r : Set.Icc (0 : ℝ) 1) :
    M.fanBasePath f r ∈ K.faceCarrier (K.faceEdge f.1 f.2.1).1 := by
  apply M.fanFaceMap_mem_baseEdge_of_center_eq_zero f
  exact M.fanBaseSimplexPath_apply_center f r
theorem edgeParameterValue_fanFaceMap_of_center_eq_zero
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0) :
    M.edgeParameterValue (K.faceEdge f.1 f.2.1) (M.fanFaceMap f x) =
      x (M.fanFirstVertex f) *
          M.edgeParameterValue (K.faceEdge f.1 f.2.1)
            (M.fanFirstVertex f).1 +
        x (M.fanSecondVertex f) *
          M.edgeParameterValue (K.faceEdge f.1 f.2.1)
            (M.fanSecondVertex f).1 := by
  classical
  let e := K.faceEdge f.1 f.2.1
  let c := M.fanCenterVertex f
  let p := M.fanFirstVertex f
  let q := M.fanSecondVertex f
  have hcNot : c ∉ ({p, q} : Finset _) := by
    simp [c, p, q, M.fanCenterVertex_ne_first f,
      M.fanCenterVertex_ne_second f]
  have hpNot : p ∉ ({q} : Finset _) := by
    simp [p, q, M.fanFirstVertex_ne_second f]
  have hpEdge : p.1 ∈ K.faceCarrier e.1 := by
    exact ((M.mem_edgeMarks_iff e _).mp
      (M.edgeIntervalFirst_mem_edgeMarks e f.2.2)).2
  have hqEdge : q.1 ∈ K.faceCarrier e.1 := by
    exact ((M.mem_edgeMarks_iff e _).mp
      (M.edgeIntervalSecond_mem_edgeMarks e f.2.2)).2
  have hmapEdge : M.fanFaceMap f x ∈ K.faceCarrier e.1 :=
    M.fanFaceMap_mem_baseEdge_of_center_eq_zero f x hxCenter
  rw [M.edgeParameterValue_eq e hmapEdge,
    K.edgeParameter_eq_secondCoordinate]
  change (∑ z, x z * z.1.1 (K.edgeSecond e)) =
    x p * M.edgeParameterValue e p.1 +
      x q * M.edgeParameterValue e q.1
  rw [M.fanVertex_univ f, Finset.sum_insert hcNot,
    Finset.sum_insert hpNot, Finset.sum_singleton]
  rw [show x c = 0 from hxCenter, zero_mul, zero_add,
    M.edgeParameterValue_eq e hpEdge,
    M.edgeParameterValue_eq e hqEdge,
    K.edgeParameter_eq_secondCoordinate,
    K.edgeParameter_eq_secondCoordinate]
theorem exists_fanBasePath_eq_of_mem_faceEdge
    (t : K.Face) (i : ZMod 3) {p : K.realization}
    (hp : p ∈ K.faceCarrier (K.faceEdge t i).1) :
    ∃ j : M.EdgeInterval (K.faceEdge t i),
      ∃ r : Set.Icc (0 : ℝ) 1,
        M.fanBasePath ⟨t, i, j⟩ r = p := by
  let e := K.faceEdge t i
  let z := M.edgeParameterValue e p
  obtain ⟨j, hj⟩ := M.exists_edgeInterval_containing e p hp
  let a := M.edgeParameterValue e (M.edgeIntervalFirst e j)
  let b := M.edgeParameterValue e (M.edgeIntervalSecond e j)
  have hab : 0 < b - a := sub_pos.mpr
    (M.edgeInterval_parameter_lt e j)
  let r : Set.Icc (0 : ℝ) 1 :=
    ⟨(z - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hj.1) hab.le,
      (div_le_one hab).mpr (by linarith [hj.2])⟩
  refine ⟨j, r, ?_⟩
  apply M.edgeParameterValue_injOn e
  · exact M.fanBasePath_mem_baseEdge ⟨t, i, j⟩ r
  · exact hp
  have hformula :=
    M.edgeParameterValue_fanFaceMap_of_center_eq_zero
      ⟨t, i, j⟩ (M.fanBaseSimplexPath ⟨t, i, j⟩ r)
      (M.fanBaseSimplexPath_apply_center ⟨t, i, j⟩ r)
  rw [M.fanBaseSimplexPath_apply_first ⟨t, i, j⟩ r,
    M.fanBaseSimplexPath_apply_second ⟨t, i, j⟩ r] at hformula
  change M.edgeParameterValue e (M.fanBasePath ⟨t, i, j⟩ r) = z
  rw [show M.edgeParameterValue e (M.fanBasePath ⟨t, i, j⟩ r) =
      (1 - r.1) * a + r.1 * b by
    simpa only [fanBasePath, Function.comp_apply, fanFirstVertex,
      fanSecondVertex, e, a, b] using hformula]
  dsimp only [r]
  field_simp [hab.ne']
  ring
end EdgeMarking
theorem facePlaneHomeomorph_mem_edge_iff
    (t : K.Face) (i : ZMod 3) {p : K.realization}
    (hp : p ∈ K.faceCarrier t.1) :
    (K.facePlaneHomeomorph t ⟨p, hp⟩).1 ∈
        standardTriangleCircle.edgeSegment i ↔
      p ∈ K.faceCarrier (K.faceEdge t i).1 := by
  constructor
  · intro hchart
    rw [← K.facePlaneHomeomorph_image_edge t i] at hchart
    obtain ⟨x, hxEdge, hxchart⟩ := hchart
    have hpx : (⟨p, hp⟩ : K.ClosedFace t) = x := by
      apply (K.facePlaneHomeomorph t).injective
      apply Subtype.ext
      exact hxchart.symm
    have hval : p = x.1 := congrArg Subtype.val hpx
    rw [hval]
    exact hxEdge
  · intro hpEdge
    rw [← K.facePlaneHomeomorph_image_edge t i]
    exact ⟨⟨p, hp⟩, hpEdge, rfl⟩
theorem facePlaneCenter_mem_interior (t : K.Face) :
    (K.facePlaneHomeomorph t
      ⟨K.faceCenter t, K.faceCenter_mem_faceCarrier t⟩).1 ∈
        interior standardTrianglePlaneComplex.support := by
  let c := K.facePlaneHomeomorph t
    ⟨K.faceCenter t, K.faceCenter_mem_faceCarrier t⟩
  have hclosed : IsClosed standardTrianglePlaneComplex.support :=
    standardTrianglePlaneComplex_isTriangle.isCompact.isClosed
  by_contra hc
  have hcFrontier : c.1 ∈ frontier standardTrianglePlaneComplex.support := by
    rw [hclosed.frontier_eq]
    exact ⟨c.2, hc⟩
  have hcCircle : c.1 ∈ standardTriangleCircle.carrier := by
    rw [standardTriangleCircle_carrier, ← standardTrianglePlaneComplex_support]
    exact hcFrontier
  obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hcCircle
  change ZMod 3 at i
  have hcEdge : K.faceCenter t ∈ K.faceCarrier (K.faceEdge t i).1 :=
    (K.facePlaneHomeomorph_mem_edge_iff t i
      (K.faceCenter_mem_faceCarrier t)).mp hci
  exact (K.faceCenter_ne_mem_faceEdge t i hcEdge) rfl
theorem face_val_eq_lineMap_of_plane_eq
    (t : K.Face) (p q : K.ClosedFace t) (r : ℝ)
    (hplane : (K.facePlaneHomeomorph t p).1 =
      AffineMap.lineMap
        (K.facePlaneHomeomorph t
          ⟨K.faceCenter t, K.faceCenter_mem_faceCarrier t⟩).1
        (K.facePlaneHomeomorph t q).1 r) :
    p.1.1 =
      AffineMap.lineMap (K.faceCenter t).1 q.1.1 r := by
  let c : K.ClosedFace t :=
    ⟨K.faceCenter t, K.faceCenter_mem_faceCarrier t⟩
  have hpInv := K.facePlaneHomeomorph_symm_val t
    (K.facePlaneHomeomorph t p)
  have hcInv := K.facePlaneHomeomorph_symm_val t
    (K.facePlaneHomeomorph t c)
  have hqInv := K.facePlaneHomeomorph_symm_val t
    (K.facePlaneHomeomorph t q)
  rw [(K.facePlaneHomeomorph t).symm_apply_apply] at hpInv hcInv hqInv
  calc
    p.1.1 = K.facePlaneInverseAffine t
        (K.facePlaneHomeomorph t p).1 := hpInv
    _ = K.facePlaneInverseAffine t
        (AffineMap.lineMap
          (K.facePlaneHomeomorph t c).1
          (K.facePlaneHomeomorph t q).1 r) := by rw [hplane]
    _ = AffineMap.lineMap
        (K.facePlaneInverseAffine t
          (K.facePlaneHomeomorph t c).1)
        (K.facePlaneInverseAffine t
          (K.facePlaneHomeomorph t q).1) r := by
      rw [AffineMap.apply_lineMap]
    _ = AffineMap.lineMap (K.faceCenter t).1 q.1.1 r := by
      rw [← hcInv, ← hqInv]
namespace EdgeMarking
variable {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
theorem exists_fanFaceMap_eq_of_mem_faceCarrier
    (t : K.Face) {p : K.realization} (hp : p ∈ K.faceCarrier t.1) :
    ∃ i : ZMod 3, ∃ j : M.EdgeInterval (K.faceEdge t i),
      ∃ x : stdSimplex ℝ {q // q ∈ M.fanFaceVertices ⟨t, i, j⟩},
        M.fanFaceMap ⟨t, i, j⟩ x = p := by
  let pClosed : K.ClosedFace t := ⟨p, hp⟩
  let cClosed : K.ClosedFace t :=
    ⟨K.faceCenter t, K.faceCenter_mem_faceCarrier t⟩
  let pPlane := K.facePlaneHomeomorph t pClosed
  let cPlane := K.facePlaneHomeomorph t cClosed
  obtain ⟨y, hyFrontier, hpSegment⟩ := exists_frontier_endpoint
    standardTrianglePlaneComplex_isTriangle.convex
    standardTrianglePlaneComplex_isTriangle.isCompact
    (K.facePlaneCenter_mem_interior t) pPlane.2
    standardTrianglePlaneComplex_isTriangle.frontier_nonempty
  have hclosed : IsClosed standardTrianglePlaneComplex.support :=
    standardTrianglePlaneComplex_isTriangle.isCompact.isClosed
  have hySupport : y ∈ standardTrianglePlaneComplex.support :=
    hclosed.frontier_subset hyFrontier
  let ySupport : standardTrianglePlaneComplex.support := ⟨y, hySupport⟩
  let qClosed : K.ClosedFace t :=
    (K.facePlaneHomeomorph t).symm ySupport
  have hqPlane : K.facePlaneHomeomorph t qClosed = ySupport :=
    (K.facePlaneHomeomorph t).apply_symm_apply ySupport
  have hyCircle : y ∈ standardTriangleCircle.carrier := by
    rw [standardTriangleCircle_carrier, ← standardTrianglePlaneComplex_support]
    exact hyFrontier
  obtain ⟨i, hyEdge⟩ := Set.mem_iUnion.mp hyCircle
  change ZMod 3 at i
  have hqEdge : qClosed.1 ∈ K.faceCarrier (K.faceEdge t i).1 := by
    apply (K.facePlaneHomeomorph_mem_edge_iff t i qClosed.2).mp
    rw [hqPlane]
    exact hyEdge
  obtain ⟨j, s, hbase⟩ :=
    M.exists_fanBasePath_eq_of_mem_faceEdge t i hqEdge
  rw [segment_eq_image_lineMap] at hpSegment
  obtain ⟨r, hr, hrPlane⟩ := hpSegment
  let rIcc : Set.Icc (0 : ℝ) 1 := ⟨r, hr⟩
  let f : M.FanFace := ⟨t, i, j⟩
  let center : stdSimplex ℝ {q // q ∈ M.fanFaceVertices f} :=
    stdSimplex.vertex (M.fanCenterVertex f)
  let base := M.fanBaseSimplexPath f s
  let x := M.fanSimplexLineMap f center base rIcc
  refine ⟨i, j, x, ?_⟩
  have hplane : (K.facePlaneHomeomorph t pClosed).1 =
      AffineMap.lineMap
        (K.facePlaneHomeomorph t cClosed).1
        (K.facePlaneHomeomorph t qClosed).1 r := by
    calc
      (K.facePlaneHomeomorph t pClosed).1 = pPlane.1 := rfl
      _ = AffineMap.lineMap cPlane.1 y r := hrPlane.symm
      _ = AffineMap.lineMap
          (K.facePlaneHomeomorph t cClosed).1
          (K.facePlaneHomeomorph t qClosed).1 r := by
        rw [hqPlane]
  have hpVal := K.face_val_eq_lineMap_of_plane_eq t
    pClosed qClosed r hplane
  have hbaseMap : M.fanFaceMap f base = qClosed.1 := by
    simpa only [fanBasePath, Function.comp_apply, f, base] using hbase
  apply Subtype.ext
  calc
    (M.fanFaceMap f x).1 =
        AffineMap.lineMap
          (M.fanFaceMap f center).1
          (M.fanFaceMap f base).1 r :=
      M.fanFaceMap_simplexLineMap f center base rIcc
    _ = AffineMap.lineMap (K.faceCenter t).1 qClosed.1.1 r := by
      rw [M.fanFaceMap_vertex f (M.fanCenterVertex f), hbaseMap]
      rfl
    _ = p.1 := hpVal.symm
noncomputable def fanNormalizedBaseParameter (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) < 1) :
    Set.Icc (0 : ℝ) 1 := by
  let d := 1 - x (M.fanCenterVertex f)
  have hd : 0 < d := sub_pos.mpr hxCenter
  have hsum := M.fanWeights_sum f x
  change x (M.fanCenterVertex f) +
      x (M.fanFirstVertex f) +
    x (M.fanSecondVertex f) = 1 at hsum
  have hsecondNonneg := x.2.1 (M.fanSecondVertex f)
  have hfirstNonneg := x.2.1 (M.fanFirstVertex f)
  refine ⟨x (M.fanSecondVertex f) / d, ?_, ?_⟩
  · exact div_nonneg hsecondNonneg hd.le
  · apply (div_le_one hd).mpr
    dsimp only [d]
    change x (M.fanSecondVertex f) ≤
      1 - x (M.fanCenterVertex f)
    calc
      x (M.fanSecondVertex f) ≤
          x (M.fanFirstVertex f) + x (M.fanSecondVertex f) :=
        le_add_of_nonneg_left hfirstNonneg
      _ = 1 - x (M.fanCenterVertex f) := by
        rw [← hsum]
        ring
noncomputable def fanNormalizedBasePoint (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) < 1) :
    stdSimplex ℝ {p // p ∈ M.fanFaceVertices f} :=
  M.fanBaseSimplexPath f (M.fanNormalizedBaseParameter f x hxCenter)
@[simp] theorem fanNormalizedBasePoint_apply_center (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) < 1) :
    M.fanNormalizedBasePoint f x hxCenter (M.fanCenterVertex f) = 0 :=
  M.fanBaseSimplexPath_apply_center f _
@[simp] theorem fanNormalizedBasePoint_apply_second (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) < 1) :
    M.fanNormalizedBasePoint f x hxCenter (M.fanSecondVertex f) =
      x (M.fanSecondVertex f) / (1 - x (M.fanCenterVertex f)) := by
  rw [fanNormalizedBasePoint, M.fanBaseSimplexPath_apply_second]
  rfl
@[simp] theorem fanNormalizedBasePoint_apply_first (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) < 1) :
    M.fanNormalizedBasePoint f x hxCenter (M.fanFirstVertex f) =
      x (M.fanFirstVertex f) / (1 - x (M.fanCenterVertex f)) := by
  rw [fanNormalizedBasePoint, M.fanBaseSimplexPath_apply_first]
  change 1 - x (M.fanSecondVertex f) /
      (1 - x (M.fanCenterVertex f)) =
    x (M.fanFirstVertex f) / (1 - x (M.fanCenterVertex f))
  have hsum := M.fanWeights_sum f x
  change x (M.fanCenterVertex f) +
      x (M.fanFirstVertex f) +
    x (M.fanSecondVertex f) = 1 at hsum
  have hden : 1 - x (M.fanCenterVertex f) ≠ 0 :=
    (sub_pos.mpr hxCenter).ne'
  have hnum :
      (1 - x (M.fanCenterVertex f)) -
          x (M.fanSecondVertex f) =
        x (M.fanFirstVertex f) := by
    rw [← hsum]
    ring
  field_simp [hden]
  linarith [hnum]
theorem fanFaceMap_eq_lineMap_normalizedBase (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) < 1) :
    (M.fanFaceMap f x).1 =
      AffineMap.lineMap (K.faceCenter f.1).1
        (M.fanFaceMap f (M.fanNormalizedBasePoint f x hxCenter)).1
        (1 - x (M.fanCenterVertex f)) := by
  classical
  let c := M.fanCenterVertex f
  let p := M.fanFirstVertex f
  let q := M.fanSecondVertex f
  let d := 1 - x c
  have hd : d ≠ 0 := (sub_pos.mpr hxCenter).ne'
  have hcNot : c ∉ ({p, q} : Finset _) := by
    simp [c, p, q, M.fanCenterVertex_ne_first f,
      M.fanCenterVertex_ne_second f]
  have hpNot : p ∉ ({q} : Finset _) := by
    simp [p, q, M.fanFirstVertex_ne_second f]
  funext v
  change (∑ r, x r * r.1.1 v) = _
  rw [M.fanVertex_univ f, Finset.sum_insert hcNot,
    Finset.sum_insert hpNot, Finset.sum_singleton,
    AffineMap.lineMap_apply_module]
  change x c * c.1.1 v + (x p * p.1.1 v + x q * q.1.1 v) =
    (1 - d) * (K.faceCenter f.1).1 v +
      d * (∑ r, M.fanNormalizedBasePoint f x hxCenter r * r.1.1 v)
  rw [M.fanVertex_univ f, Finset.sum_insert hcNot,
    Finset.sum_insert hpNot, Finset.sum_singleton,
    M.fanNormalizedBasePoint_apply_center f x hxCenter,
    M.fanNormalizedBasePoint_apply_first f x hxCenter,
    M.fanNormalizedBasePoint_apply_second f x hxCenter]
  change x c * c.1.1 v + (x p * p.1.1 v + x q * q.1.1 v) =
    (1 - d) * (K.faceCenter f.1).1 v +
      d * (0 * c.1.1 v +
        (x p / d * p.1.1 v + x q / d * q.1.1 v))
  have hcval : c.1.1 = (K.faceCenter f.1).1 := rfl
  rw [hcval]
  dsimp only [d, c] at hd ⊢
  field_simp [hd]
  ring
theorem fanFaceMap_opposite (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}) :
    (M.fanFaceMap f x).1 (K.faceVertex f.1 (f.2.1 + 2)) =
      x (M.fanCenterVertex f) / 3 := by
  classical
  let c := M.fanCenterVertex f
  let opposite := K.faceVertex f.1 (f.2.1 + 2)
  change (∑ p, x p * p.1.1 opposite) = x c / 3
  rw [Finset.sum_eq_single c]
  · have hc : c.1.1 opposite = 1 / 3 := by
      simpa only [c, fanCenterVertex, opposite] using
        K.faceCenter_coordinate f.1
          (K.faceVertex_mem f.1 (f.2.1 + 2))
    rw [hc]
    ring
  · intro p _ hpc
    have hp := p.2
    simp only [fanFaceVertices, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp
    · exact False.elim (hpc (Subtype.ext hp))
    · rw [mul_eq_zero]
      apply Or.inr
      have hpEdge :
          p.1 ∈ K.faceCarrier (K.faceEdge f.1 f.2.1).1 := by
        simpa only [hp] using
          ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
            (M.edgeIntervalFirst_mem_edgeMarks
              (K.faceEdge f.1 f.2.1) f.2.2)).2
      exact hpEdge opposite
        (K.intrinsicFaceVertex_add_two_not_mem_faceEdge f.1 f.2.1)
    · rw [mul_eq_zero]
      apply Or.inr
      have hpEdge :
          p.1 ∈ K.faceCarrier (K.faceEdge f.1 f.2.1).1 := by
        simpa only [hp] using
          ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
            (M.edgeIntervalSecond_mem_edgeMarks
              (K.faceEdge f.1 f.2.1) f.2.2)).2
      exact hpEdge opposite
        (K.intrinsicFaceVertex_add_two_not_mem_faceEdge f.1 f.2.1)
  · intro hcNot
    simp at hcNot
theorem fanFaceMap_faceVertex_lower_bound (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (i : ZMod 3) :
    x (M.fanCenterVertex f) / 3 ≤
      (M.fanFaceMap f x).1 (K.faceVertex f.1 i) := by
  classical
  let c := M.fanCenterVertex f
  have hcValue : c.1.1 (K.faceVertex f.1 i) = 1 / 3 := by
    simpa only [c, fanCenterVertex] using
      K.faceCenter_coordinate f.1 (K.faceVertex_mem f.1 i)
  have hterm :
      x c * c.1.1 (K.faceVertex f.1 i) ≤
        ∑ p, x p * p.1.1 (K.faceVertex f.1 i) :=
    Finset.single_le_sum
      (fun p _ ↦ mul_nonneg (x.2.1 p) (p.1.2.1.1 _))
      (Finset.mem_univ c)
  change x c / 3 ≤
    ∑ p, x p * p.1.1 (K.faceVertex f.1 i)
  rw [hcValue] at hterm
  simpa only [c, div_eq_mul_inv, one_mul] using hterm
theorem fanCenterWeight_eq_of_faceMap_eq_of_parent_eq
    (t : K.Face) (i j : ZMod 3)
    (a : M.EdgeInterval (K.faceEdge t i))
    (b : M.EdgeInterval (K.faceEdge t j))
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices ⟨t, i, a⟩}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices ⟨t, j, b⟩}}
    (hxy : M.fanFaceMap ⟨t, i, a⟩ x =
      M.fanFaceMap ⟨t, j, b⟩ y) :
    x (M.fanCenterVertex ⟨t, i, a⟩) =
      y (M.fanCenterVertex ⟨t, j, b⟩) := by
  have hval := congrArg Subtype.val hxy
  have hxOpp := M.fanFaceMap_opposite ⟨t, i, a⟩ x
  have hyAtX := M.fanFaceMap_faceVertex_lower_bound
    ⟨t, j, b⟩ y (i + 2)
  have hyOpp := M.fanFaceMap_opposite ⟨t, j, b⟩ y
  have hxAtY := M.fanFaceMap_faceVertex_lower_bound
    ⟨t, i, a⟩ x (j + 2)
  have hleYX :
      y (M.fanCenterVertex ⟨t, j, b⟩) ≤
        x (M.fanCenterVertex ⟨t, i, a⟩) := by
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3)).mp
    calc
      y (M.fanCenterVertex ⟨t, j, b⟩) / 3 ≤
          (M.fanFaceMap ⟨t, j, b⟩ y).1
            (K.faceVertex t (i + 2)) := hyAtX
      _ = (M.fanFaceMap ⟨t, i, a⟩ x).1
            (K.faceVertex t (i + 2)) := congrFun hval (K.faceVertex t (i + 2)) |>.symm
      _ = x (M.fanCenterVertex ⟨t, i, a⟩) / 3 := hxOpp
  have hleXY :
      x (M.fanCenterVertex ⟨t, i, a⟩) ≤
        y (M.fanCenterVertex ⟨t, j, b⟩) := by
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3)).mp
    calc
      x (M.fanCenterVertex ⟨t, i, a⟩) / 3 ≤
          (M.fanFaceMap ⟨t, i, a⟩ x).1
            (K.faceVertex t (j + 2)) := hxAtY
      _ = (M.fanFaceMap ⟨t, j, b⟩ y).1
            (K.faceVertex t (j + 2)) := congrFun hval (K.faceVertex t (j + 2))
      _ = y (M.fanCenterVertex ⟨t, j, b⟩) / 3 := hyOpp
  exact le_antisymm hleXY hleYX
theorem fanBaseWeights_sum_of_center_eq_zero (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0) :
    x (M.fanFirstVertex f) + x (M.fanSecondVertex f) = 1 := by
  have hsum := M.fanWeights_sum f x
  change x (M.fanCenterVertex f) +
      x (M.fanFirstVertex f) +
    x (M.fanSecondVertex f) = 1 at hsum
  rw [hxCenter, zero_add] at hsum
  exact hsum
theorem edgeParameterValue_fanFaceMap_mem_Ioo_of_center_eq_zero
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0)
    (hxFirst : 0 < x (M.fanFirstVertex f))
    (hxSecond : 0 < x (M.fanSecondVertex f)) :
    M.edgeParameterValue (K.faceEdge f.1 f.2.1) (M.fanFaceMap f x) ∈
      Set.Ioo
        (M.edgeParameterValue (K.faceEdge f.1 f.2.1)
          (M.fanFirstVertex f).1)
        (M.edgeParameterValue (K.faceEdge f.1 f.2.1)
          (M.fanSecondVertex f).1) := by
  have hformula :=
    M.edgeParameterValue_fanFaceMap_of_center_eq_zero f x hxCenter
  have hsum := M.fanBaseWeights_sum_of_center_eq_zero f x hxCenter
  have hfirst := M.edgeInterval_parameter_lt
    (K.faceEdge f.1 f.2.1) f.2.2
  let z := M.edgeParameterValue (K.faceEdge f.1 f.2.1)
    (M.fanFaceMap f x)
  let a := M.edgeParameterValue (K.faceEdge f.1 f.2.1)
    (M.fanFirstVertex f).1
  let b := M.edgeParameterValue (K.faceEdge f.1 f.2.1)
    (M.fanSecondVertex f).1
  let α := x (M.fanFirstVertex f)
  let β := x (M.fanSecondVertex f)
  have hzLeft : z = a + β * (b - a) := by
    calc
      z = α * a + β * b := hformula
      _ = (α + β) * a + β * (b - a) := by ring
      _ = a + β * (b - a) := by rw [hsum, one_mul]
  have hzRight : z = b - α * (b - a) := by
    calc
      z = α * a + β * b := hformula
      _ = (α + β) * b - α * (b - a) := by ring
      _ = b - α * (b - a) := by rw [hsum, one_mul]
  constructor
  · change a < z
    rw [hzLeft]
    exact lt_add_of_pos_right _ (mul_pos hxSecond (sub_pos.mpr hfirst))
  · change z < b
    rw [hzRight]
    exact sub_lt_self _ (mul_pos hxFirst (sub_pos.mpr hfirst))
theorem fanFaceMap_not_mem_points_of_center_zero_of_base_weights_pos
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0)
    (hxFirst : 0 < x (M.fanFirstVertex f))
    (hxSecond : 0 < x (M.fanSecondVertex f)) :
    M.fanFaceMap f x ∉ M.points := by
  intro hxMarked
  let e := K.faceEdge f.1 f.2.1
  have hxEdge : M.fanFaceMap f x ∈ K.faceCarrier e.1 :=
    M.fanFaceMap_mem_baseEdge_of_center_eq_zero f x hxCenter
  have hxEdgeMark : M.fanFaceMap f x ∈ M.edgeMarks e :=
    (M.mem_edgeMarks_iff e _).mpr ⟨hxMarked, hxEdge⟩
  exact M.not_edgeMark_parameter_mem_Ioo e f.2.2 hxEdgeMark
    (M.edgeParameterValue_fanFaceMap_mem_Ioo_of_center_eq_zero
      f x hxCenter hxFirst hxSecond)
theorem fanFaceMap_mem_edgePath_image_Ioo_of_center_zero_of_base_weights_pos
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0)
    (hxFirst : 0 < x (M.fanFirstVertex f))
    (hxSecond : 0 < x (M.fanSecondVertex f)) :
    M.fanFaceMap f x ∈
      K.edgePath (K.faceEdge f.1 f.2.1) ''
        {r : Set.Icc (0 : ℝ) 1 | 0 < r.1 ∧ r.1 < 1} := by
  let e := K.faceEdge f.1 f.2.1
  have hxEdge : M.fanFaceMap f x ∈ K.faceCarrier e.1 :=
    M.fanFaceMap_mem_baseEdge_of_center_eq_zero f x hxCenter
  let r := K.edgeParameter e (M.fanFaceMap f x) hxEdge
  refine ⟨r, ?_, K.edgePath_edgeParameter e _ hxEdge⟩
  have hxIoo :=
    M.edgeParameterValue_fanFaceMap_mem_Ioo_of_center_eq_zero
      f x hxCenter hxFirst hxSecond
  have hfirstEdge :
      (M.fanFirstVertex f).1 ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e _).mp
      (M.edgeIntervalFirst_mem_edgeMarks e f.2.2)).2
  have hsecondEdge :
      (M.fanSecondVertex f).1 ∈ K.faceCarrier e.1 :=
    ((M.mem_edgeMarks_iff e _).mp
      (M.edgeIntervalSecond_mem_edgeMarks e f.2.2)).2
  have hfirstIcc :=
    M.edgeParameterValue_mem_Icc e hfirstEdge
  have hsecondIcc :=
    M.edgeParameterValue_mem_Icc e hsecondEdge
  change 0 < (r : ℝ) ∧ (r : ℝ) < 1
  rw [show (r : ℝ) =
      M.edgeParameterValue e (M.fanFaceMap f x) by
    exact (M.edgeParameterValue_eq e hxEdge).symm]
  exact ⟨hfirstIcc.1.trans_lt hxIoo.1, hxIoo.2.trans_le hsecondIcc.2⟩
theorem fanCenterWeight_eq_zero_of_faceMap_eq_of_parent_ne
    {f g : M.FanFace} (hfg : f.1 ≠ g.1)
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices g}}
    (hxy : M.fanFaceMap f x = M.fanFaceMap g y) :
    x (M.fanCenterVertex f) = 0 := by
  apply le_antisymm
  · apply le_of_not_gt
    intro hxCenter
    have hsubset : f.1.1 ⊆ g.1.1 := by
      intro v hvf
      by_contra hvg
      let vf : f.1.1 := ⟨v, hvf⟩
      let k : Fin 3 := (K.faceVertexEquiv f.1).symm vf
      let i : ZMod 3 := (ZMod.finEquiv 3) k
      have hi : K.faceVertex f.1 i = v := by
        change ((K.faceVertexEquiv f.1)
          ((ZMod.finEquiv 3).symm ((ZMod.finEquiv 3) k))).1 = v
        rw [(ZMod.finEquiv 3).symm_apply_apply,
          (K.faceVertexEquiv f.1).apply_symm_apply]
      have hlower := M.fanFaceMap_faceVertex_lower_bound f x i
      have hzero :
          (M.fanFaceMap g y).1 (K.faceVertex f.1 i) = 0 :=
        M.fanFaceMap_mem_faceCarrier g y _ (by simpa only [hi] using hvg)
      have hcoord := congrArg
        (fun z : K.realization ↦ z.1 (K.faceVertex f.1 i)) hxy
      rw [hcoord, hzero] at hlower
      nlinarith
    have hval : f.1.1 = g.1.1 :=
      Finset.eq_of_subset_of_card_le hsubset (by
        rw [K.faces_card f.1.1 f.1.2, K.faces_card g.1.1 g.1.2])
    exact hfg (Subtype.ext hval)
  · exact x.2.1 _
theorem extendFaceCoordinates_fanFace (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}) :
    extendFaceCoordinates (M.fanFaceVertices f) x =
      Pi.single (M.fanCenterVertex f).1
          (x (M.fanCenterVertex f)) +
        Pi.single (M.fanFirstVertex f).1
          (x (M.fanFirstVertex f)) +
        Pi.single (M.fanSecondVertex f).1
          (x (M.fanSecondVertex f)) := by
  classical
  let c := M.fanCenterVertex f
  let p := M.fanFirstVertex f
  let q := M.fanSecondVertex f
  have hcp : c.1 ≠ p.1 := fun h ↦
    M.fanCenterVertex_ne_first f (Subtype.ext h)
  have hcq : c.1 ≠ q.1 := fun h ↦
    M.fanCenterVertex_ne_second f (Subtype.ext h)
  have hpq : p.1 ≠ q.1 := fun h ↦
    M.fanFirstVertex_ne_second f (Subtype.ext h)
  funext v
  by_cases hvc : v = c.1
  · subst v
    have hcMem : c.1 ∈ M.fanFaceVertices f := c.2
    rw [extendFaceCoordinates_of_mem _ _ hcMem]
    have hcEq : (⟨c.1, hcMem⟩ :
        {z // z ∈ M.fanFaceVertices f}) = c := Subtype.ext rfl
    rw [hcEq]
    simp [c, p, q, hcp, hcq]
  by_cases hvp : v = p.1
  · subst v
    have hpMem : p.1 ∈ M.fanFaceVertices f := p.2
    rw [extendFaceCoordinates_of_mem _ _ hpMem]
    have hpEq : (⟨p.1, hpMem⟩ :
        {z // z ∈ M.fanFaceVertices f}) = p := Subtype.ext rfl
    rw [hpEq]
    simp [c, p, q, hcp, hpq]
  by_cases hvq : v = q.1
  · subst v
    have hqMem : q.1 ∈ M.fanFaceVertices f := q.2
    rw [extendFaceCoordinates_of_mem _ _ hqMem]
    have hqEq : (⟨q.1, hqMem⟩ :
        {z // z ∈ M.fanFaceVertices f}) = q := Subtype.ext rfl
    rw [hqEq]
    simp [c, p, q, hcq, hpq]
  · have hvNot : v ∉ M.fanFaceVertices f := by
      intro hv
      simp only [fanFaceVertices, Finset.mem_insert,
        Finset.mem_singleton] at hv
      exact hv.elim hvc (fun h ↦ h.elim hvp hvq)
    rw [extendFaceCoordinates_of_notMem _ _ hvNot]
    simp [c, p, q, hvc, hvp, hvq]
theorem fanEndpointData_of_center_eq_zero_of_not_base_weights_pos
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0)
    (hxNot : ¬(0 < x (M.fanFirstVertex f) ∧
      0 < x (M.fanSecondVertex f))) :
    ((M.fanFaceMap f x).1 = (M.fanFirstVertex f).1 ∧
      extendFaceCoordinates (M.fanFaceVertices f) x =
        Pi.single (M.fanFirstVertex f).1 1) ∨
    ((M.fanFaceMap f x).1 = (M.fanSecondVertex f).1 ∧
      extendFaceCoordinates (M.fanFaceVertices f) x =
        Pi.single (M.fanSecondVertex f).1 1) := by
  classical
  have hsum := M.fanBaseWeights_sum_of_center_eq_zero f x hxCenter
  have hxFirstNonneg := x.2.1 (M.fanFirstVertex f)
  have hxSecondNonneg := x.2.1 (M.fanSecondVertex f)
  by_cases hxFirst : x (M.fanFirstVertex f) = 0
  · right
    have hxSecond : x (M.fanSecondVertex f) = 1 := by
      rw [hxFirst, zero_add] at hsum
      exact hsum
    have hxCenter' : x.1 (M.fanCenterVertex f) = 0 := hxCenter
    have hxFirst' : x.1 (M.fanFirstVertex f) = 0 := hxFirst
    have hxSecond' : x.1 (M.fanSecondVertex f) = 1 := hxSecond
    have hxVertex : x = stdSimplex.vertex (M.fanSecondVertex f) := by
      apply Subtype.ext
      funext v
      have hv : v = M.fanCenterVertex f ∨
          v = M.fanFirstVertex f ∨ v = M.fanSecondVertex f := by
        have := Finset.mem_univ v
        rw [M.fanVertex_univ f] at this
        simpa only [Finset.mem_insert, Finset.mem_singleton] using this
      rcases hv with rfl | rfl | rfl
      · simp only [ne_eq, M.fanCenterVertex_ne_second f, not_false_eq_true, Pi.single_eq_of_ne]
        exact hxCenter'
      · simp only [ne_eq, M.fanFirstVertex_ne_second f, not_false_eq_true, Pi.single_eq_of_ne]
        exact hxFirst'
      · simp only [Pi.single_eq_same]
        exact hxSecond'
    constructor
    · rw [hxVertex, M.fanFaceMap_vertex f]
    · rw [M.extendFaceCoordinates_fanFace f x,
        hxCenter, hxFirst, hxSecond]
      simp
  · left
    have hxFirstPos : 0 < x (M.fanFirstVertex f) :=
      lt_of_le_of_ne hxFirstNonneg (Ne.symm hxFirst)
    have hxSecond : x (M.fanSecondVertex f) = 0 := by
      apply le_antisymm
      · apply le_of_not_gt
        intro hxSecondPos
        exact hxNot ⟨hxFirstPos, hxSecondPos⟩
      · exact hxSecondNonneg
    have hxFirstOne : x (M.fanFirstVertex f) = 1 := by
      rw [hxSecond, add_zero] at hsum
      exact hsum
    have hxCenter' : x.1 (M.fanCenterVertex f) = 0 := hxCenter
    have hxFirstOne' : x.1 (M.fanFirstVertex f) = 1 := hxFirstOne
    have hxSecond' : x.1 (M.fanSecondVertex f) = 0 := hxSecond
    have hxVertex : x = stdSimplex.vertex (M.fanFirstVertex f) := by
      apply Subtype.ext
      funext v
      have hv : v = M.fanCenterVertex f ∨
          v = M.fanFirstVertex f ∨ v = M.fanSecondVertex f := by
        have := Finset.mem_univ v
        rw [M.fanVertex_univ f] at this
        simpa only [Finset.mem_insert, Finset.mem_singleton] using this
      rcases hv with rfl | rfl | rfl
      · simp only [ne_eq, M.fanCenterVertex_ne_first f, not_false_eq_true, Pi.single_eq_of_ne]
        exact hxCenter'
      · simp only [Pi.single_eq_same]
        exact hxFirstOne'
      · simp only [ne_eq, M.fanFirstVertex_ne_second f, not_false_eq_true, Pi.single_eq_of_ne']
        exact hxSecond'
    constructor
    · rw [hxVertex, M.fanFaceMap_vertex f]
    · rw [M.extendFaceCoordinates_fanFace f x,
        hxCenter, hxFirstOne, hxSecond]
      simp
theorem fanExtendedCoordinates_eq_of_faceMap_eq_of_center_zero_of_base_weights_pos
    {f g : M.FanFace}
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices g}}
    (hxy : M.fanFaceMap f x = M.fanFaceMap g y)
    (hxCenter : x (M.fanCenterVertex f) = 0)
    (hyCenter : y (M.fanCenterVertex g) = 0)
    (hxFirst : 0 < x (M.fanFirstVertex f))
    (hxSecond : 0 < x (M.fanSecondVertex f))
    (hyFirst : 0 < y (M.fanFirstVertex g))
    (hySecond : 0 < y (M.fanSecondVertex g)) :
    extendFaceCoordinates (M.fanFaceVertices f) x =
      extendFaceCoordinates (M.fanFaceVertices g) y := by
  let e := K.faceEdge f.1 f.2.1
  let d := K.faceEdge g.1 g.2.1
  have hxOpen :=
    M.fanFaceMap_mem_edgePath_image_Ioo_of_center_zero_of_base_weights_pos
      f x hxCenter hxFirst hxSecond
  have hyOpen :=
    M.fanFaceMap_mem_edgePath_image_Ioo_of_center_zero_of_base_weights_pos
      g y hyCenter hyFirst hySecond
  have hedge : e = d := by
    by_contra hed
    have hdisjoint := K.disjoint_edgePath_image_Ioo hed
    exact Set.disjoint_left.mp hdisjoint hxOpen (by
      rw [hxy]
      exact hyOpen)
  have hxIoo :=
    M.edgeParameterValue_fanFaceMap_mem_Ioo_of_center_eq_zero
      f x hxCenter hxFirst hxSecond
  have hyIoo :=
    M.edgeParameterValue_fanFaceMap_mem_Ioo_of_center_eq_zero
      g y hyCenter hyFirst hySecond
  have hparameter :
      M.edgeParameterValue e (M.fanFaceMap f x) =
        M.edgeParameterValue d (M.fanFaceMap g y) := by
    rw [hedge, hxy]
  have hyIoo' :
      M.edgeParameterValue e (M.fanFaceMap f x) ∈
        Set.Ioo
          (M.edgeParameterValue d (M.edgeIntervalFirst d g.2.2))
          (M.edgeParameterValue d (M.edgeIntervalSecond d g.2.2)) := by
    rw [hparameter]
    simpa only [fanFirstVertex, fanSecondVertex, d] using hyIoo
  have hends :=
    M.edgeInterval_endpoints_eq_of_edge_eq_of_parameter_mem_Ioo
      hedge f.2.2 g.2.2
      (by simpa only [fanFirstVertex, fanSecondVertex, e] using hxIoo)
      hyIoo'
  have hfirstVal : (M.fanFirstVertex f).1 = (M.fanFirstVertex g).1 := by
    simpa only [fanFirstVertex, e, d] using hends.1
  have hsecondVal : (M.fanSecondVertex f).1 = (M.fanSecondVertex g).1 := by
    simpa only [fanSecondVertex, e, d] using hends.2
  have hfirstParameter :
      M.edgeParameterValue e (M.fanFirstVertex f).1 =
        M.edgeParameterValue d (M.fanFirstVertex g).1 := by
    rw [hedge, hfirstVal]
  have hsecondParameter :
      M.edgeParameterValue e (M.fanSecondVertex f).1 =
        M.edgeParameterValue d (M.fanSecondVertex g).1 := by
    rw [hedge, hsecondVal]
  have hxSum := M.fanBaseWeights_sum_of_center_eq_zero f x hxCenter
  have hySum := M.fanBaseWeights_sum_of_center_eq_zero g y hyCenter
  have hxFormula :=
    M.edgeParameterValue_fanFaceMap_of_center_eq_zero f x hxCenter
  have hyFormula :=
    M.edgeParameterValue_fanFaceMap_of_center_eq_zero g y hyCenter
  change M.edgeParameterValue e (M.fanFaceMap f x) =
      x (M.fanFirstVertex f) *
          M.edgeParameterValue e (M.fanFirstVertex f).1 +
        x (M.fanSecondVertex f) *
          M.edgeParameterValue e (M.fanSecondVertex f).1 at hxFormula
  change M.edgeParameterValue d (M.fanFaceMap g y) =
      y (M.fanFirstVertex g) *
          M.edgeParameterValue d (M.fanFirstVertex g).1 +
        y (M.fanSecondVertex g) *
          M.edgeParameterValue d (M.fanSecondVertex g).1 at hyFormula
  have hstrict := M.edgeInterval_parameter_lt e f.2.2
  change M.edgeParameterValue e (M.fanFirstVertex f).1 <
    M.edgeParameterValue e (M.fanSecondVertex f).1 at hstrict
  have hxNormalized :
      M.edgeParameterValue e (M.fanFaceMap f x) =
        M.edgeParameterValue e (M.fanFirstVertex f).1 +
          x (M.fanSecondVertex f) *
            (M.edgeParameterValue e (M.fanSecondVertex f).1 -
              M.edgeParameterValue e (M.fanFirstVertex f).1) := by
    calc
      M.edgeParameterValue e (M.fanFaceMap f x) =
          x (M.fanFirstVertex f) *
              M.edgeParameterValue e (M.fanFirstVertex f).1 +
            x (M.fanSecondVertex f) *
              M.edgeParameterValue e (M.fanSecondVertex f).1 := hxFormula
      _ = (x (M.fanFirstVertex f) + x (M.fanSecondVertex f)) *
              M.edgeParameterValue e (M.fanFirstVertex f).1 +
            x (M.fanSecondVertex f) *
              (M.edgeParameterValue e (M.fanSecondVertex f).1 -
                M.edgeParameterValue e (M.fanFirstVertex f).1) := by ring
      _ = _ := by rw [hxSum, one_mul]
  have hyNormalized :
      M.edgeParameterValue d (M.fanFaceMap g y) =
        M.edgeParameterValue d (M.fanFirstVertex g).1 +
          y (M.fanSecondVertex g) *
            (M.edgeParameterValue d (M.fanSecondVertex g).1 -
              M.edgeParameterValue d (M.fanFirstVertex g).1) := by
    calc
      M.edgeParameterValue d (M.fanFaceMap g y) =
          y (M.fanFirstVertex g) *
              M.edgeParameterValue d (M.fanFirstVertex g).1 +
            y (M.fanSecondVertex g) *
              M.edgeParameterValue d (M.fanSecondVertex g).1 := hyFormula
      _ = (y (M.fanFirstVertex g) + y (M.fanSecondVertex g)) *
              M.edgeParameterValue d (M.fanFirstVertex g).1 +
            y (M.fanSecondVertex g) *
              (M.edgeParameterValue d (M.fanSecondVertex g).1 -
                M.edgeParameterValue d (M.fanFirstVertex g).1) := by ring
      _ = _ := by rw [hySum, one_mul]
  have hyNormalized' :
      M.edgeParameterValue e (M.fanFaceMap f x) =
        M.edgeParameterValue e (M.fanFirstVertex f).1 +
          y (M.fanSecondVertex g) *
            (M.edgeParameterValue e (M.fanSecondVertex f).1 -
              M.edgeParameterValue e (M.fanFirstVertex f).1) := by
    calc
      M.edgeParameterValue e (M.fanFaceMap f x) =
          M.edgeParameterValue d (M.fanFaceMap g y) := hparameter
      _ = M.edgeParameterValue d (M.fanFirstVertex g).1 +
          y (M.fanSecondVertex g) *
            (M.edgeParameterValue d (M.fanSecondVertex g).1 -
              M.edgeParameterValue d (M.fanFirstVertex g).1) := hyNormalized
      _ = _ := by rw [← hfirstParameter, ← hsecondParameter]
  have hsecondWeight :
      x (M.fanSecondVertex f) = y (M.fanSecondVertex g) := by
    have hmul :
        x (M.fanSecondVertex f) *
            (M.edgeParameterValue e (M.fanSecondVertex f).1 -
              M.edgeParameterValue e (M.fanFirstVertex f).1) =
          y (M.fanSecondVertex g) *
            (M.edgeParameterValue e (M.fanSecondVertex f).1 -
              M.edgeParameterValue e (M.fanFirstVertex f).1) := by
      linarith [hxNormalized, hyNormalized']
    exact mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt hstrict)) hmul
  have hfirstWeight :
      x (M.fanFirstVertex f) = y (M.fanFirstVertex g) := by
    linarith [hxSum, hySum, hsecondWeight]
  rw [M.extendFaceCoordinates_fanFace f x,
    M.extendFaceCoordinates_fanFace g y, hxCenter, hyCenter]
  simp only [Pi.single_zero, zero_add]
  rw [hfirstVal, hsecondVal, hfirstWeight, hsecondWeight]
theorem fanFaceMap_mem_points_of_center_zero_of_not_base_weights_pos
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) = 0)
    (hxNot : ¬(0 < x (M.fanFirstVertex f) ∧
      0 < x (M.fanSecondVertex f))) :
    M.fanFaceMap f x ∈ M.points := by
  rcases M.fanEndpointData_of_center_eq_zero_of_not_base_weights_pos
      f x hxCenter hxNot with hxEnd | hxEnd
  · have hmap : M.fanFaceMap f x = (M.fanFirstVertex f).1 :=
      Subtype.ext hxEnd.1
    rw [hmap]
    exact ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
      (M.edgeIntervalFirst_mem_edgeMarks
        (K.faceEdge f.1 f.2.1) f.2.2)).1
  · have hmap : M.fanFaceMap f x = (M.fanSecondVertex f).1 :=
      Subtype.ext hxEnd.1
    rw [hmap]
    exact ((M.mem_edgeMarks_iff (K.faceEdge f.1 f.2.1) _).mp
      (M.edgeIntervalSecond_mem_edgeMarks
        (K.faceEdge f.1 f.2.1) f.2.2)).1
theorem fanExtendedCoordinates_eq_of_faceMap_eq_of_center_zero
    {f g : M.FanFace}
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices g}}
    (hxy : M.fanFaceMap f x = M.fanFaceMap g y)
    (hxCenter : x (M.fanCenterVertex f) = 0)
    (hyCenter : y (M.fanCenterVertex g) = 0) :
    extendFaceCoordinates (M.fanFaceVertices f) x =
      extendFaceCoordinates (M.fanFaceVertices g) y := by
  let xPos := 0 < x (M.fanFirstVertex f) ∧
    0 < x (M.fanSecondVertex f)
  let yPos := 0 < y (M.fanFirstVertex g) ∧
    0 < y (M.fanSecondVertex g)
  by_cases hxPos : xPos
  · by_cases hyPos : yPos
    · exact
        M.fanExtendedCoordinates_eq_of_faceMap_eq_of_center_zero_of_base_weights_pos
          hxy hxCenter hyCenter hxPos.1 hxPos.2 hyPos.1 hyPos.2
    · have hyMarked :=
        M.fanFaceMap_mem_points_of_center_zero_of_not_base_weights_pos
          g y hyCenter hyPos
      have hxMarked : M.fanFaceMap f x ∈ M.points := by
        rw [hxy]
        exact hyMarked
      exact False.elim
        (M.fanFaceMap_not_mem_points_of_center_zero_of_base_weights_pos
          f x hxCenter hxPos.1 hxPos.2 hxMarked)
  · have hxMarked :=
      M.fanFaceMap_mem_points_of_center_zero_of_not_base_weights_pos
        f x hxCenter hxPos
    have hyNot : ¬yPos := by
      intro hyPos
      have hyMarked : M.fanFaceMap g y ∈ M.points := by
        rw [← hxy]
        exact hxMarked
      exact M.fanFaceMap_not_mem_points_of_center_zero_of_base_weights_pos
        g y hyCenter hyPos.1 hyPos.2 hyMarked
    rcases M.fanEndpointData_of_center_eq_zero_of_not_base_weights_pos
        f x hxCenter hxPos with hxEnd | hxEnd
    · rcases M.fanEndpointData_of_center_eq_zero_of_not_base_weights_pos
          g y hyCenter hyNot with hyEnd | hyEnd
      · have hvFun :
            (M.fanFirstVertex f).1.1 = (M.fanFirstVertex g).1.1 :=
          hxEnd.1.symm.trans ((congrArg Subtype.val hxy).trans hyEnd.1)
        have hv : (M.fanFirstVertex f).1 = (M.fanFirstVertex g).1 :=
          Subtype.ext hvFun
        rw [hxEnd.2, hyEnd.2, hv]
      · have hvFun :
            (M.fanFirstVertex f).1.1 = (M.fanSecondVertex g).1.1 :=
          hxEnd.1.symm.trans ((congrArg Subtype.val hxy).trans hyEnd.1)
        have hv : (M.fanFirstVertex f).1 = (M.fanSecondVertex g).1 :=
          Subtype.ext hvFun
        rw [hxEnd.2, hyEnd.2, hv]
    · rcases M.fanEndpointData_of_center_eq_zero_of_not_base_weights_pos
          g y hyCenter hyNot with hyEnd | hyEnd
      · have hvFun :
            (M.fanSecondVertex f).1.1 = (M.fanFirstVertex g).1.1 :=
          hxEnd.1.symm.trans ((congrArg Subtype.val hxy).trans hyEnd.1)
        have hv : (M.fanSecondVertex f).1 = (M.fanFirstVertex g).1 :=
          Subtype.ext hvFun
        rw [hxEnd.2, hyEnd.2, hv]
      · have hvFun :
            (M.fanSecondVertex f).1.1 = (M.fanSecondVertex g).1.1 :=
          hxEnd.1.symm.trans ((congrArg Subtype.val hxy).trans hyEnd.1)
        have hv : (M.fanSecondVertex f).1 = (M.fanSecondVertex g).1 :=
          Subtype.ext hvFun
        rw [hxEnd.2, hyEnd.2, hv]
theorem fanNormalizedBaseFaceMap_eq_of_same_parent
    (t : K.Face) (i j : ZMod 3)
    (a : M.EdgeInterval (K.faceEdge t i))
    (b : M.EdgeInterval (K.faceEdge t j))
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices ⟨t, i, a⟩}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices ⟨t, j, b⟩}}
    (hxy : M.fanFaceMap ⟨t, i, a⟩ x =
      M.fanFaceMap ⟨t, j, b⟩ y)
    (hxCenter : x (M.fanCenterVertex ⟨t, i, a⟩) < 1)
    (hyCenter : y (M.fanCenterVertex ⟨t, j, b⟩) < 1) :
    M.fanFaceMap ⟨t, i, a⟩
        (M.fanNormalizedBasePoint ⟨t, i, a⟩ x hxCenter) =
      M.fanFaceMap ⟨t, j, b⟩
        (M.fanNormalizedBasePoint ⟨t, j, b⟩ y hyCenter) := by
  let cx := x (M.fanCenterVertex ⟨t, i, a⟩)
  let cy := y (M.fanCenterVertex ⟨t, j, b⟩)
  have hc : cx = cy :=
    M.fanCenterWeight_eq_of_faceMap_eq_of_parent_eq t i j a b hxy
  have hxLine :=
    M.fanFaceMap_eq_lineMap_normalizedBase ⟨t, i, a⟩ x hxCenter
  have hyLine :=
    M.fanFaceMap_eq_lineMap_normalizedBase ⟨t, j, b⟩ y hyCenter
  apply Subtype.ext
  funext v
  have hline :
      AffineMap.lineMap (K.faceCenter t).1
          (M.fanFaceMap ⟨t, i, a⟩
            (M.fanNormalizedBasePoint ⟨t, i, a⟩ x hxCenter)).1
          (1 - cx) =
        AffineMap.lineMap (K.faceCenter t).1
          (M.fanFaceMap ⟨t, j, b⟩
            (M.fanNormalizedBasePoint ⟨t, j, b⟩ y hyCenter)).1
          (1 - cy) := by
    rw [← hxLine, ← hyLine]
    exact congrArg Subtype.val hxy
  have hcoord := congrFun hline v
  rw [AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module, ← hc] at hcoord
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
  have hd : 1 - cx ≠ 0 := (sub_pos.mpr hxCenter).ne'
  apply mul_left_cancel₀ hd
  nlinarith
theorem extendFaceCoordinates_eq_center_add_smul_normalizedBase
    (f : M.FanFace)
    (x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f})
    (hxCenter : x (M.fanCenterVertex f) < 1) :
    extendFaceCoordinates (M.fanFaceVertices f) x =
      Pi.single (M.fanCenterVertex f).1
          (x (M.fanCenterVertex f)) +
        (1 - x (M.fanCenterVertex f)) •
          extendFaceCoordinates (M.fanFaceVertices f)
            (M.fanNormalizedBasePoint f x hxCenter) := by
  classical
  let d := 1 - x (M.fanCenterVertex f)
  have hd : d ≠ 0 := (sub_pos.mpr hxCenter).ne'
  have hfirst : d • Pi.single (M.fanFirstVertex f).1
        (x (M.fanFirstVertex f) / d) =
      Pi.single (M.fanFirstVertex f).1
        (x (M.fanFirstVertex f)) := by
    funext v
    by_cases hv : (M.fanFirstVertex f).1 = v
    · simp only [hv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      exact mul_div_cancel₀ _ hd
    · simp only [Pi.smul_apply, ne_eq, hv, not_false_eq_true, Pi.single_eq_of_ne', smul_eq_mul,
        mul_zero]
  have hsecond : d • Pi.single (M.fanSecondVertex f).1
        (x (M.fanSecondVertex f) / d) =
      Pi.single (M.fanSecondVertex f).1
        (x (M.fanSecondVertex f)) := by
    funext v
    by_cases hv : (M.fanSecondVertex f).1 = v
    · simp only [hv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      exact mul_div_cancel₀ _ hd
    · simp [hv]
  rw [M.extendFaceCoordinates_fanFace f x,
    M.extendFaceCoordinates_fanFace f
      (M.fanNormalizedBasePoint f x hxCenter),
    M.fanNormalizedBasePoint_apply_center f x hxCenter,
    M.fanNormalizedBasePoint_apply_first f x hxCenter,
    M.fanNormalizedBasePoint_apply_second f x hxCenter]
  dsimp only [d] at hfirst hsecond
  rw [smul_add, smul_add, Pi.single_zero, smul_zero, zero_add]
  change
    Pi.single (M.fanCenterVertex f).1
          (x (M.fanCenterVertex f)) +
        Pi.single (M.fanFirstVertex f).1
          (x (M.fanFirstVertex f)) +
      Pi.single (M.fanSecondVertex f).1
          (x (M.fanSecondVertex f)) =
      Pi.single (M.fanCenterVertex f).1
          (x (M.fanCenterVertex f)) +
        ((1 - x (M.fanCenterVertex f)) •
            Pi.single (M.fanFirstVertex f).1
              (x (M.fanFirstVertex f) /
                (1 - x (M.fanCenterVertex f))) +
          (1 - x (M.fanCenterVertex f)) •
            Pi.single (M.fanSecondVertex f).1
              (x (M.fanSecondVertex f) /
                (1 - x (M.fanCenterVertex f))))
  rw [hfirst, hsecond, add_assoc]
theorem fanExtendedCoordinates_eq_of_faceMap_eq_of_same_parent
    (t : K.Face) (i j : ZMod 3)
    (a : M.EdgeInterval (K.faceEdge t i))
    (b : M.EdgeInterval (K.faceEdge t j))
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices ⟨t, i, a⟩}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices ⟨t, j, b⟩}}
    (hxy : M.fanFaceMap ⟨t, i, a⟩ x =
      M.fanFaceMap ⟨t, j, b⟩ y) :
    extendFaceCoordinates (M.fanFaceVertices ⟨t, i, a⟩) x =
      extendFaceCoordinates (M.fanFaceVertices ⟨t, j, b⟩) y := by
  have hc := M.fanCenterWeight_eq_of_faceMap_eq_of_parent_eq
    t i j a b hxy
  have hxSum := M.fanWeights_sum ⟨t, i, a⟩ x
  have hySum := M.fanWeights_sum ⟨t, j, b⟩ y
  change x (M.fanCenterVertex ⟨t, i, a⟩) +
      x (M.fanFirstVertex ⟨t, i, a⟩) +
    x (M.fanSecondVertex ⟨t, i, a⟩) = 1 at hxSum
  change y (M.fanCenterVertex ⟨t, j, b⟩) +
      y (M.fanFirstVertex ⟨t, j, b⟩) +
    y (M.fanSecondVertex ⟨t, j, b⟩) = 1 at hySum
  have hxFirstNonneg := x.2.1 (M.fanFirstVertex ⟨t, i, a⟩)
  have hxSecondNonneg := x.2.1 (M.fanSecondVertex ⟨t, i, a⟩)
  have hyFirstNonneg := y.2.1 (M.fanFirstVertex ⟨t, j, b⟩)
  have hySecondNonneg := y.2.1 (M.fanSecondVertex ⟨t, j, b⟩)
  change 0 ≤ x (M.fanFirstVertex ⟨t, i, a⟩) at hxFirstNonneg
  change 0 ≤ x (M.fanSecondVertex ⟨t, i, a⟩) at hxSecondNonneg
  change 0 ≤ y (M.fanFirstVertex ⟨t, j, b⟩) at hyFirstNonneg
  change 0 ≤ y (M.fanSecondVertex ⟨t, j, b⟩) at hySecondNonneg
  have hxCenterLe : x (M.fanCenterVertex ⟨t, i, a⟩) ≤ 1 := by
    linarith
  have hyCenterLe : y (M.fanCenterVertex ⟨t, j, b⟩) ≤ 1 := by
    linarith
  by_cases hxOne : x (M.fanCenterVertex ⟨t, i, a⟩) = 1
  · have hyOne : y (M.fanCenterVertex ⟨t, j, b⟩) = 1 :=
      hc.symm.trans hxOne
    have hxFirstZero : x (M.fanFirstVertex ⟨t, i, a⟩) = 0 := by
      linarith
    have hxSecondZero : x (M.fanSecondVertex ⟨t, i, a⟩) = 0 := by
      linarith
    have hyFirstZero : y (M.fanFirstVertex ⟨t, j, b⟩) = 0 := by
      linarith
    have hySecondZero : y (M.fanSecondVertex ⟨t, j, b⟩) = 0 := by
      linarith
    rw [M.extendFaceCoordinates_fanFace ⟨t, i, a⟩ x,
      M.extendFaceCoordinates_fanFace ⟨t, j, b⟩ y,
      hxOne, hyOne, hxFirstZero, hxSecondZero,
      hyFirstZero, hySecondZero]
    simp only [Pi.single_zero, add_zero]
    rfl
  · have hxCenter : x (M.fanCenterVertex ⟨t, i, a⟩) < 1 :=
      lt_of_le_of_ne hxCenterLe hxOne
    have hyOne : y (M.fanCenterVertex ⟨t, j, b⟩) ≠ 1 := by
      intro h
      exact hxOne (hc.trans h)
    have hyCenter : y (M.fanCenterVertex ⟨t, j, b⟩) < 1 :=
      lt_of_le_of_ne hyCenterLe hyOne
    have hbaseMap :=
      M.fanNormalizedBaseFaceMap_eq_of_same_parent
        t i j a b hxy hxCenter hyCenter
    have hbaseCoords :=
      M.fanExtendedCoordinates_eq_of_faceMap_eq_of_center_zero hbaseMap
        (M.fanNormalizedBasePoint_apply_center ⟨t, i, a⟩ x hxCenter)
        (M.fanNormalizedBasePoint_apply_center ⟨t, j, b⟩ y hyCenter)
    calc
      extendFaceCoordinates (M.fanFaceVertices ⟨t, i, a⟩) x =
          Pi.single (M.fanCenterVertex ⟨t, i, a⟩).1
              (x (M.fanCenterVertex ⟨t, i, a⟩)) +
            (1 - x (M.fanCenterVertex ⟨t, i, a⟩)) •
              extendFaceCoordinates (M.fanFaceVertices ⟨t, i, a⟩)
                (M.fanNormalizedBasePoint ⟨t, i, a⟩ x hxCenter) :=
        M.extendFaceCoordinates_eq_center_add_smul_normalizedBase
          ⟨t, i, a⟩ x hxCenter
      _ = Pi.single (M.fanCenterVertex ⟨t, j, b⟩).1
              (y (M.fanCenterVertex ⟨t, j, b⟩)) +
            (1 - y (M.fanCenterVertex ⟨t, j, b⟩)) •
              extendFaceCoordinates (M.fanFaceVertices ⟨t, j, b⟩)
                (M.fanNormalizedBasePoint ⟨t, j, b⟩ y hyCenter) := by
        change Pi.single (K.faceCenter t)
              (x (M.fanCenterVertex ⟨t, i, a⟩)) +
            (1 - x (M.fanCenterVertex ⟨t, i, a⟩)) •
              extendFaceCoordinates (M.fanFaceVertices ⟨t, i, a⟩)
                (M.fanNormalizedBasePoint ⟨t, i, a⟩ x hxCenter) =
          Pi.single (K.faceCenter t)
              (y (M.fanCenterVertex ⟨t, j, b⟩)) +
            (1 - y (M.fanCenterVertex ⟨t, j, b⟩)) •
              extendFaceCoordinates (M.fanFaceVertices ⟨t, j, b⟩)
                (M.fanNormalizedBasePoint ⟨t, j, b⟩ y hyCenter)
        rw [hc, hbaseCoords]
      _ = extendFaceCoordinates (M.fanFaceVertices ⟨t, j, b⟩) y :=
        (M.extendFaceCoordinates_eq_center_add_smul_normalizedBase
          ⟨t, j, b⟩ y hyCenter).symm
theorem fanExtendedCoordinates_eq_of_faceMap_eq
    {f g : M.FanFace}
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices g}}
    (hxy : M.fanFaceMap f x = M.fanFaceMap g y) :
    extendFaceCoordinates (M.fanFaceVertices f) x =
      extendFaceCoordinates (M.fanFaceVertices g) y := by
  by_cases hfg : f.1 = g.1
  · rcases f with ⟨t, i, a⟩
    rcases g with ⟨s, j, b⟩
    dsimp only at hfg
    subst s
    exact M.fanExtendedCoordinates_eq_of_faceMap_eq_of_same_parent
      t i j a b hxy
  · have hxCenter :=
      M.fanCenterWeight_eq_zero_of_faceMap_eq_of_parent_ne hfg hxy
    have hyCenter :=
      M.fanCenterWeight_eq_zero_of_faceMap_eq_of_parent_ne
        (Ne.symm hfg) hxy.symm
    exact M.fanExtendedCoordinates_eq_of_faceMap_eq_of_center_zero
      hxy hxCenter hyCenter
noncomputable def fanVertices : Finset K.realization :=
  (Finset.univ : Finset M.FanFace).biUnion M.fanFaceVertices
abbrev FanVertex := {p : K.realization // p ∈ M.fanVertices}
noncomputable def fanVertexEmbedding (f : M.FanFace) :
    {p // p ∈ M.fanFaceVertices f} ↪ M.FanVertex where
  toFun p := ⟨p.1, Finset.mem_biUnion.mpr
    ⟨f, Finset.mem_univ f, p.2⟩⟩
  inj' := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z : M.FanVertex ↦ z.1) hpq
noncomputable abbrev globalFanFaceVertices (f : M.FanFace) :
    Finset M.FanVertex :=
  (M.fanFaceVertices f).attach.map (M.fanVertexEmbedding f)
theorem mem_globalFanFaceVertices_iff (f : M.FanFace) (v : M.FanVertex) :
    v ∈ M.globalFanFaceVertices f ↔
      v.1 ∈ M.fanFaceVertices f := by
  constructor
  · intro hv
    obtain ⟨p, -, hp⟩ := Finset.mem_map.mp hv
    have hval : p.1 = v.1 := congrArg Subtype.val hp
    rw [← hval]
    exact p.2
  · intro hv
    let p : {p // p ∈ M.fanFaceVertices f} := ⟨v.1, hv⟩
    apply Finset.mem_map.mpr
    refine ⟨p, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl
noncomputable def globalFanCenter (f : M.FanFace) : M.FanVertex :=
  M.fanVertexEmbedding f (M.fanCenterVertex f)
noncomputable def globalFanFirst (f : M.FanFace) : M.FanVertex :=
  M.fanVertexEmbedding f (M.fanFirstVertex f)
noncomputable def globalFanSecond (f : M.FanFace) : M.FanVertex :=
  M.fanVertexEmbedding f (M.fanSecondVertex f)
theorem globalFanFaceVertices_eq (f : M.FanFace) :
    M.globalFanFaceVertices f =
      {M.globalFanCenter f, M.globalFanFirst f, M.globalFanSecond f} := by
  ext v
  rw [M.mem_globalFanFaceVertices_iff]
  simp only [fanFaceVertices, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hv | hv | hv)
    · exact Or.inl (Subtype.ext hv)
    · exact Or.inr (Or.inl (Subtype.ext hv))
    · exact Or.inr (Or.inr (Subtype.ext hv))
  · rintro (hv | hv | hv)
    · exact Or.inl (congrArg Subtype.val hv)
    · exact Or.inr (Or.inl (congrArg Subtype.val hv))
    · exact Or.inr (Or.inr (congrArg Subtype.val hv))
noncomputable def fanFaceVertexEquiv (f : M.FanFace) :
    {v // v ∈ M.globalFanFaceVertices f} ≃
      {p // p ∈ M.fanFaceVertices f} where
  toFun v := ⟨v.1.1,
    (M.mem_globalFanFaceVertices_iff f v.1).mp v.2⟩
  invFun p := ⟨⟨p.1, Finset.mem_biUnion.mpr
      ⟨f, Finset.mem_univ f, p.2⟩⟩,
    (M.mem_globalFanFaceVertices_iff f _).mpr p.2⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl
@[simp] theorem fanFaceVertexEquiv_apply_val (f : M.FanFace)
    (v : {v // v ∈ M.globalFanFaceVertices f}) :
    (M.fanFaceVertexEquiv f v).1 = v.1.1 := rfl
noncomputable def fanRelabelSimplex (f : M.FanFace)
    (x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f}) :
    stdSimplex ℝ {p // p ∈ M.fanFaceVertices f} :=
  stdSimplex.map (M.fanFaceVertexEquiv f) x
theorem fanRelabel_extended_apply (f : M.FanFace)
    (x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f})
    (v : M.FanVertex) :
    extendFaceCoordinates (M.fanFaceVertices f)
        (M.fanRelabelSimplex f x) v.1 =
      extendFaceCoordinates (M.globalFanFaceVertices f) x v := by
  classical
  by_cases hv : v ∈ M.globalFanFaceVertices f
  · have hp : v.1 ∈ M.fanFaceVertices f :=
      (M.mem_globalFanFaceVertices_iff f v).mp hv
    rw [extendFaceCoordinates_of_mem _ _ hp,
      extendFaceCoordinates_of_mem _ _ hv]
    simp only [fanRelabelSimplex, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply]
    let q : {q // q ∈ M.globalFanFaceVertices f} := ⟨v, hv⟩
    have hfilter : Finset.univ.filter
        (fun z : {z // z ∈ M.globalFanFaceVertices f} ↦
          M.fanFaceVertexEquiv f z = ⟨v.1, hp⟩) = {q} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hz
        have hactual : z.1.1 = q.1.1 := by
          simpa only [M.fanFaceVertexEquiv_apply_val f] using
            congrArg
              (fun w : {p // p ∈ M.fanFaceVertices f} ↦ w.1) hz
        exact Subtype.ext (Subtype.ext hactual)
      · intro hz
        subst z
        apply Subtype.ext
        rfl
    rw [hfilter]
    simp [q]
  · have hp : v.1 ∉ M.fanFaceVertices f :=
      fun hp ↦ hv ((M.mem_globalFanFaceVertices_iff f v).mpr hp)
    rw [extendFaceCoordinates_of_notMem _ _ hp,
      extendFaceCoordinates_of_notMem _ _ hv]
theorem fanRelabel_extended_eq_iff
    {f g : M.FanFace}
    {x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f}}
    {y : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices g}} :
    extendFaceCoordinates (M.fanFaceVertices f)
        (M.fanRelabelSimplex f x) =
      extendFaceCoordinates (M.fanFaceVertices g)
        (M.fanRelabelSimplex g y) ↔
    extendFaceCoordinates (M.globalFanFaceVertices f) x =
      extendFaceCoordinates (M.globalFanFaceVertices g) y := by
  constructor
  · intro h
    funext v
    rw [← M.fanRelabel_extended_apply f x v,
      ← M.fanRelabel_extended_apply g y v,
      congrFun h v.1]
  · intro h
    funext p
    by_cases hpf : p ∈ M.fanFaceVertices f
    · let v : M.FanVertex :=
        ⟨p, Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hpf⟩⟩
      have hv := congrFun h v
      rw [← M.fanRelabel_extended_apply f x v,
        ← M.fanRelabel_extended_apply g y v] at hv
      exact hv
    · by_cases hpg : p ∈ M.fanFaceVertices g
      · let v : M.FanVertex :=
          ⟨p, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hpg⟩⟩
        have hv := congrFun h v
        rw [← M.fanRelabel_extended_apply f x v,
          ← M.fanRelabel_extended_apply g y v] at hv
        exact hv
      · rw [extendFaceCoordinates_of_notMem _ _ hpf,
          extendFaceCoordinates_of_notMem _ _ hpg]
noncomputable def globalFanFaceMap (f : M.FanFace) :
    stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f} → K.realization :=
  fun x ↦ M.fanFaceMap f (M.fanRelabelSimplex f x)
theorem continuous_globalFanFaceMap (f : M.FanFace) :
    Continuous (M.globalFanFaceMap f) :=
  (M.continuous_fanFaceMap f).comp
    (stdSimplex.continuous_map (M.fanFaceVertexEquiv f))
theorem range_globalFanFaceMap (f : M.FanFace) :
    Set.range (M.globalFanFaceMap f) = Set.range (M.fanFaceMap f) := by
  apply Set.Subset.antisymm
  · rintro p ⟨x, rfl⟩
    exact Set.mem_range_self _
  · rintro p ⟨x, rfl⟩
    let y := stdSimplex.map (M.fanFaceVertexEquiv f).symm x
    refine ⟨y, congrArg (M.fanFaceMap f) ?_⟩
    change stdSimplex.map (M.fanFaceVertexEquiv f) y = x
    dsimp only [y]
    rw [stdSimplex.map_comp_apply]
    have he : (M.fanFaceVertexEquiv f : _ → _) ∘
        (M.fanFaceVertexEquiv f).symm = id := by
      funext z
      exact (M.fanFaceVertexEquiv f).apply_symm_apply z
    rw [he, stdSimplex.map_id_apply]
theorem globalFanFaceMap_mem_faceCarrier (f : M.FanFace)
    (x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f}) :
    M.globalFanFaceMap f x ∈ K.faceCarrier f.1.1 :=
  M.fanFaceMap_mem_faceCarrier f (M.fanRelabelSimplex f x)
noncomputable def fanBarycentricAffine :
    (M.FanVertex → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ) :=
  (∑ v : M.FanVertex,
    (LinearMap.proj v).smulRight (v.1.1 : K.Vertex → ℝ)).toAffineMap
@[simp] theorem fanBarycentricAffine_apply (z : M.FanVertex → ℝ) :
    M.fanBarycentricAffine z =
      fun k ↦ ∑ v : M.FanVertex, z v * v.1.1 k := by
  funext k
  simp [fanBarycentricAffine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
theorem globalFanFaceMap_val_eq_fanBarycentricAffine
    (f : M.FanFace)
    (x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f}) :
    (M.globalFanFaceMap f x).1 =
      M.fanBarycentricAffine
        (extendFaceCoordinates (M.globalFanFaceVertices f) x) := by
  classical
  funext k
  change (∑ p : {p // p ∈ M.fanFaceVertices f},
      M.fanRelabelSimplex f x p * p.1.1 k) =
    M.fanBarycentricAffine
      (extendFaceCoordinates (M.globalFanFaceVertices f) x) k
  rw [M.fanBarycentricAffine_apply]
  change (∑ p : {p // p ∈ M.fanFaceVertices f},
      M.fanRelabelSimplex f x p * p.1.1 k) =
    ∑ v : M.FanVertex,
      extendFaceCoordinates (M.globalFanFaceVertices f) x v * v.1.1 k
  have hsupport :
      (∑ v : M.FanVertex,
          extendFaceCoordinates (M.globalFanFaceVertices f) x v * v.1.1 k) =
        ∑ v ∈ M.globalFanFaceVertices f,
          extendFaceCoordinates (M.globalFanFaceVertices f) x v * v.1.1 k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    rw [extendFaceCoordinates_of_notMem _ _ hv, zero_mul]
  rw [hsupport]
  rw [← sum_attach_mul_eq_sum_extendFaceCoordinates
    (M.globalFanFaceVertices f) x (fun v ↦ v.1.1 k)]
  let e := M.fanFaceVertexEquiv f
  calc
    (∑ p : {p // p ∈ M.fanFaceVertices f},
        M.fanRelabelSimplex f x p * p.1.1 k) =
      ∑ v : {v // v ∈ M.globalFanFaceVertices f},
        M.fanRelabelSimplex f x (e v) * (e v).1.1 k :=
      (e.sum_comp
        (fun p ↦ M.fanRelabelSimplex f x p * p.1.1 k)).symm
    _ = ∑ v : {v // v ∈ M.globalFanFaceVertices f},
        x v * v.1.1.1 k := by
      apply Finset.sum_congr rfl
      intro v _
      have hweight := M.fanRelabel_extended_apply f x v.1
      change extendFaceCoordinates (M.fanFaceVertices f)
          (M.fanRelabelSimplex f x) (e v).1 =
        extendFaceCoordinates (M.globalFanFaceVertices f) x v.1 at hweight
      rw [extendFaceCoordinates_of_mem _ _ (e v).2,
        extendFaceCoordinates_of_mem _ _ v.2] at hweight
      rw [hweight]
      rfl
theorem fanFaceMap_eq_of_extendedCoordinates_eq
    {f g : M.FanFace}
    {x : stdSimplex ℝ {p // p ∈ M.fanFaceVertices f}}
    {y : stdSimplex ℝ {p // p ∈ M.fanFaceVertices g}}
    (hxy : extendFaceCoordinates (M.fanFaceVertices f) x =
      extendFaceCoordinates (M.fanFaceVertices g) y) :
    M.fanFaceMap f x = M.fanFaceMap g y := by
  apply Subtype.ext
  funext v
  change (∑ p, x p * p.1.1 v) = ∑ p, y p * p.1.1 v
  exact sum_extendFaceCoordinates_eq_of_eq x y hxy (fun p ↦ p.1 v)
theorem globalFanFaceMap_eq_of_extendedCoordinates_eq
    {f g : M.FanFace}
    {x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f}}
    {y : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices g}}
    (hxy : extendFaceCoordinates (M.globalFanFaceVertices f) x =
      extendFaceCoordinates (M.globalFanFaceVertices g) y) :
    M.globalFanFaceMap f x = M.globalFanFaceMap g y :=
  M.fanFaceMap_eq_of_extendedCoordinates_eq
    ((M.fanRelabel_extended_eq_iff).mpr hxy)
theorem globalFanExtendedCoordinates_eq_of_faceMap_eq
    {f g : M.FanFace}
    {x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f}}
    {y : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices g}}
    (hxy : M.globalFanFaceMap f x = M.globalFanFaceMap g y) :
    extendFaceCoordinates (M.globalFanFaceVertices f) x =
      extendFaceCoordinates (M.globalFanFaceVertices g) y :=
  (M.fanRelabel_extended_eq_iff).mp
    (M.fanExtendedCoordinates_eq_of_faceMap_eq hxy)
theorem globalFanFaceMap_eq_iff
    {f g : M.FanFace}
    {x : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices f}}
    {y : stdSimplex ℝ {v // v ∈ M.globalFanFaceVertices g}} :
    M.globalFanFaceMap f x = M.globalFanFaceMap g y ↔
      extendFaceCoordinates (M.globalFanFaceVertices f) x =
        extendFaceCoordinates (M.globalFanFaceVertices g) y :=
  ⟨M.globalFanExtendedCoordinates_eq_of_faceMap_eq,
    M.globalFanFaceMap_eq_of_extendedCoordinates_eq⟩
noncomputable abbrev markedFanLocallyFiniteTriangleComplex :
    LocallyFiniteTriangleComplex K.realization where
  Vertex := M.FanVertex
  vertexDecidableEq := inferInstance
  Face := M.FanFace
  faceDecidableEq := inferInstance
  faceVertices := M.globalFanFaceVertices
  faceVertices_card := by
    intro f
    rw [globalFanFaceVertices, Finset.card_map, Finset.card_attach,
      M.fanFaceVertices_card f]
  vertex_used := by
    rintro ⟨p, hp⟩
    obtain ⟨f, -, hpf⟩ := Finset.mem_biUnion.mp hp
    exact ⟨f, (M.mem_globalFanFaceVertices_iff f _).mpr hpf⟩
  faceMap := M.globalFanFaceMap
  faceMap_continuous := M.continuous_globalFanFaceMap
  faceMap_eq_iff := by
    intro f g x y
    exact M.globalFanFaceMap_eq_iff
  locallyFinite := locallyFinite_of_finite _
theorem markedFanLocallyFiniteTriangleComplex_support :
    M.markedFanLocallyFiniteTriangleComplex.support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  rcases p.2.2 with ⟨t, ht, hpt⟩
  let T : K.Face := ⟨t, ht⟩
  obtain ⟨i, j, x, hx⟩ :=
    M.exists_fanFaceMap_eq_of_mem_faceCarrier T hpt
  rw [LocallyFiniteTriangleComplex.support]
  apply Set.mem_iUnion.mpr
  refine ⟨(⟨T, i, j⟩ : M.FanFace), ?_⟩
  change p ∈ Set.range (M.globalFanFaceMap ⟨T, i, j⟩)
  rw [M.range_globalFanFaceMap]
  exact ⟨x, hx⟩
noncomputable def markedFanGeometricTriangulation :
    GeometricTriangulation K.realization :=
  M.markedFanLocallyFiniteTriangleComplex.toGeometricTriangulation
    M.markedFanLocallyFiniteTriangleComplex_support
noncomputable def markedFanHomeomorph :
    M.markedFanLocallyFiniteTriangleComplex.compactIntrinsic.realization ≃ₜ
      K.realization := by
  let L := M.markedFanLocallyFiniteTriangleComplex
  let e : L.compactIntrinsic.realization ≃ K.realization :=
    Equiv.ofBijective L.compactEval ⟨L.injective_compactEval, by
      intro y
      have hy : y ∈ L.support := by
        rw [M.markedFanLocallyFiniteTriangleComplex_support]
        exact Set.mem_univ y
      rw [← L.range_compactEval] at hy
      exact hy⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := e) L.continuous_compactEval
@[simp] theorem markedFanHomeomorph_apply
    (x : M.markedFanLocallyFiniteTriangleComplex.compactIntrinsic.realization) :
    M.markedFanHomeomorph x =
      M.markedFanLocallyFiniteTriangleComplex.compactEval x :=
  rfl
noncomputable def markedFanSubdivision : K.Subdivision where
  refined := M.markedFanLocallyFiniteTriangleComplex.compactIntrinsic
  homeo := M.markedFanHomeomorph
  affineOnFace := by
    intro s hs
    let L := M.markedFanLocallyFiniteTriangleComplex
    letI : Fintype L.Vertex :=
      M.markedFanLocallyFiniteTriangleComplex.compactIntrinsic.vertexFintype
    change s ∈ L.compactIntrinsic.faces at hs
    rw [L.compactIntrinsic_faces] at hs
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hs
    change M.FanFace at f
    refine ⟨M.fanBarycentricAffine, ?_⟩
    intro x hx
    have heval := L.compactEval_eq_faceMap f x hx
    have hhomeo :
        (M.markedFanHomeomorph x).1 =
          (L.compactEval x).1 :=
      congrArg Subtype.val
        (M.markedFanHomeomorph_apply x)
    rw [hhomeo, heval]
    change (M.globalFanFaceMap f
      (L.restrictToFace (M.globalFanFaceVertices f)
        ⟨x.1, x.2.1⟩ hx)).1 = M.fanBarycentricAffine x.1
    erw [M.globalFanFaceMap_val_eq_fanBarycentricAffine]
    apply congrArg M.fanBarycentricAffine
    funext v
    by_cases hv : v ∈ M.globalFanFaceVertices f
    · erw [extendFaceCoordinates_of_mem _ _ hv]
      rfl
    · erw [extendFaceCoordinates_of_notMem _ _ hv]
      exact (hx v hv).symm
  subordinate := by
    intro s hs
    let L := M.markedFanLocallyFiniteTriangleComplex
    letI : Fintype L.Vertex :=
      M.markedFanLocallyFiniteTriangleComplex.compactIntrinsic.vertexFintype
    change s ∈ L.compactIntrinsic.faces at hs
    rw [L.compactIntrinsic_faces] at hs
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hs
    change M.FanFace at f
    refine ⟨f.1.1, f.1.2, ?_⟩
    intro x hx
    have heval := L.compactEval_eq_faceMap f x hx
    have hhomeo :
        M.markedFanHomeomorph x =
          L.compactEval x :=
      M.markedFanHomeomorph_apply x
    rw [hhomeo, heval]
    change M.globalFanFaceMap f
      (L.restrictToFace (M.globalFanFaceVertices f)
        ⟨x.1, x.2.1⟩ hx) ∈ K.faceCarrier f.1.1
    exact M.globalFanFaceMap_mem_faceCarrier f _
end EdgeMarking
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval

end


open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open IntrinsicTwoComplex
namespace ExteriorFan

theorem param_sum {K : IntrinsicTwoComplex} (M : K.EdgeMarking) (e : K.Edge)
    {p : K.realization} (h : p ∈ K.faceCarrier e.1) :
    p.1 (K.edgeFirst e) + M.edgeParameterValue e p = 1 := by
  rw [M.edgeParameterValue_eq e h, K.edgeParameter_eq_secondCoordinate]
  calc
    _ = ∑ w ∈ e.1, p.1 w := by rw [K.edge_eq_pair e]; simp [K.edgeFirst_ne_edgeSecond e]
    _ = ∑ w, p.1 w := Finset.sum_subset (Finset.subset_univ _) (fun w _ hw ↦ h w hw)
    _ = 1 := p.2.1.2

theorem endpoints_only {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
    (e : K.Edge) (d : Finset K.Vertex) (hd : d.card ≤ 2) (hne : e.1 ≠ d)
    {p : K.realization} (h : p ∈ K.faceCarrier e.1) (h' : p ∈ K.faceCarrier d) :
    M.edgeParameterValue e p = 0 ∨ M.edgeParameterValue e p = 1 := by
  by_cases h₂ : K.edgeSecond e ∈ d
  · have hn : K.edgeFirst e ∉ d := by
      intro h₁
      apply hne
      apply Finset.eq_of_subset_of_card_le
      · rw [K.edge_eq_pair]
        exact Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂)
      · simpa only [K.card_of_mem_edges e.2] using hd
    right
    have hs := param_sum M e h
    rw [h' _ hn, zero_add] at hs
    exact hs
  · left
    rw [M.edgeParameterValue_eq e h, K.edgeParameter_eq_secondCoordinate]
    exact h' _ h₂

theorem seam_bases {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
    (P : Finset (Finset K.Vertex)) (hp : ∀ d ∈ P, d.card ≤ 2)
    (guards : ∀ e : K.Edge, e.1 ∉ P → ∃ p ∈ M.points, p ∈ K.faceCarrier e.1 ∧
      ∀ j ∈ e.1, 0 < p.1 j)
    (e : K.Edge) (j : M.EdgeInterval e)
    (ha : ∃ d ∈ P, M.edgeIntervalFirst e j ∈ K.faceCarrier d)
    (hb : ∃ d ∈ P, M.edgeIntervalSecond e j ∈ K.faceCarrier d) : e.1 ∈ P := by
  by_contra hn
  obtain ⟨d, hd, hda⟩ := ha
  obtain ⟨d', hd', hdb⟩ := hb
  have ea := endpoints_only M e d (hp _ hd) (fun h ↦ hn (h ▸ hd))
    (M.edgeIntervalFirst_mem_faceCarrier e j) hda
  have eb := endpoints_only M e d' (hp _ hd') (fun h ↦ hn (h ▸ hd'))
    (M.edgeIntervalSecond_mem_faceCarrier e j) hdb
  have hlt := M.edgeInterval_parameter_lt e j
  have hzero : M.edgeParameterValue e (M.edgeIntervalFirst e j) = 0 := by rcases ea with h|h <;> rcases eb with h'|h' <;> linarith
  have hone : M.edgeParameterValue e (M.edgeIntervalSecond e j) = 1 := by rcases eb with h|h <;> linarith
  obtain ⟨p,hm,he,hpos⟩ := guards e hn
  apply M.not_edgeMark_parameter_mem_Ioo e j ((M.mem_edgeMarks_iff e p).mpr ⟨hm,he⟩)
  rw [hzero, hone]
  constructor
  · rw [M.edgeParameterValue_eq e he, K.edgeParameter_eq_secondCoordinate]
    exact hpos _ (K.edgeSecond_mem e)
  · linarith [param_sum M e he, hpos _ (K.edgeFirst_mem e)]

theorem seam_on_fan_face {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
    (P : Finset (Finset K.Vertex)) (hp : ∀ d ∈ P, d.card ≤ 2)
    (guards : ∀ e : K.Edge, e.1 ∉ P → ∃ p ∈ M.points, p ∈ K.faceCarrier e.1 ∧
      ∀ j ∈ e.1, 0 < p.1 j)
    (f : M.FanFace) :
    let S (w : M.FanVertex) := ∃ d ∈ P, w.1 ∈ K.faceCarrier d
    (∃ w ∈ M.globalFanFaceVertices f, S w) →
      ∃ d ∈ P, ∀ w ∈ M.globalFanFaceVertices f, S w → w.1 ∈ K.faceCarrier d := by
  classical
  intro S inhabitedFace
  have hcenter : ¬S (M.globalFanCenter f) := by
    rintro ⟨d,hd,h⟩
    have hsub : f.1.1 ⊆ d := by
      intro j hj
      by_contra hn
      have hz := h j hn
      change (K.faceCenter f.1).1 j = 0 at hz
      rw [K.faceCenter_coordinate f.1 hj] at hz
      norm_num at hz
    have hle := Finset.card_le_card hsub
    rw [K.faces_card _ f.1.2] at hle
    have htwo := hp _ hd
    omega
  have ends (w : M.FanVertex) (hw : w ∈ M.globalFanFaceVertices f) (hs : S w) :
      w = M.globalFanFirst f ∨ w = M.globalFanSecond f := by
    rw [M.globalFanFaceVertices_eq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact (hcenter (h ▸ hs)).elim
    · exact h
  by_cases hA : S (M.globalFanFirst f)
  · by_cases hB : S (M.globalFanSecond f)
    · let e := K.faceEdge f.1 f.2.1
      refine ⟨e.1, seam_bases M P hp guards e f.2.2 hA hB, ?_⟩
      intro w hw hs
      rcases ends w hw hs with rfl | rfl
      · exact M.edgeIntervalFirst_mem_faceCarrier _ _
      · exact M.edgeIntervalSecond_mem_faceCarrier _ _
    · obtain ⟨d, hd, ha⟩ := hA
      refine ⟨d, hd, ?_⟩
      intro w hw hs
      rcases ends w hw hs with rfl | rfl
      · exact ha
      · exact (hB hs).elim
  · obtain ⟨w, hw, hs⟩ := inhabitedFace
    rcases ends w hw hs with rfl | rfl
    · exact (hA hs).elim
    obtain ⟨d,hd,hb⟩ := hs
    refine ⟨d, hd, ?_⟩
    intro w hw hs
    rcases ends w hw hs with rfl | rfl
    · exact (hA hs).elim
    · exact hb

end ExteriorFan


open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace ExteriorFan
open IntrinsicTwoComplex
theorem mark_used {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
    {p : K.realization} (hp : p ∈ M.points)
    (e : K.Edge) (he : p ∈ K.faceCarrier e.1) :
    ∃ f : M.FanFace, p ∈ M.fanFaceVertices f := by
  classical
  let t : K.Face := ⟨K.edgeParent e, K.edgeParent_mem e⟩
  obtain ⟨i, hi⟩ := K.exists_faceEdge_eq_of_subset t e (K.edge_subset_parent e)
  have he' : p ∈ K.faceCarrier (K.faceEdge t i).1 := hi.symm ▸ he
  clear hi he
  have he := he'
  let e := K.faceEdge t i
  obtain ⟨j, ha, hb⟩ := M.exists_edgeInterval_containing e p he
  refine ⟨⟨t, i, j⟩, ?_⟩
  have hp' := (M.mem_edgeMarks_iff e p).mpr ⟨hp, he⟩
  have hd := M.not_edgeMark_parameter_mem_Ioo e j hp'
  change p ∈ {K.faceCenter t, M.edgeIntervalFirst e j, M.edgeIntervalSecond e j}
  by_cases ha' : M.edgeParameterValue e (M.edgeIntervalFirst e j) = M.edgeParameterValue e p
  · have h := M.edgeParameterValue_injOn e (M.edgeIntervalFirst_mem_faceCarrier e j) he ha'
    simp [← h]
  · have hb' : M.edgeParameterValue e p = M.edgeParameterValue e (M.edgeIntervalSecond e j) := by
      by_contra hn
      exact hd ⟨lt_of_le_of_ne ha ha', lt_of_le_of_ne hb hn⟩
    have h := M.edgeParameterValue_injOn e he (M.edgeIntervalSecond_mem_faceCarrier e j) hb'
    simp [h]

theorem fan_eval {K : IntrinsicTwoComplex} (M : K.EdgeMarking)
    (x : M.markedFanLocallyFiniteTriangleComplex.compactIntrinsic.realization) :
    (M.markedFanHomeomorph x).1 = (fun k ↦ ∑ w : M.FanVertex, x.1 w * w.1.1 k) := by
  classical
  let L := M.markedFanLocallyFiniteTriangleComplex
  letI : Fintype L.Vertex := M.markedFanLocallyFiniteTriangleComplex.compactIntrinsic.vertexFintype
  obtain ⟨s, hs, hx⟩ := x.2.2
  change s ∈ L.compactIntrinsic.faces at hs
  rw [L.compactIntrinsic_faces] at hs
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hs
  change M.FanFace at f
  trans M.fanBarycentricAffine x.1
  swap
  · exact M.fanBarycentricAffine_apply x.1
  have heval := L.compactEval_eq_faceMap f x hx
  rw [M.markedFanHomeomorph_apply, heval]
  change (M.globalFanFaceMap f (L.restrictToFace (M.globalFanFaceVertices f)
    ⟨x.1, x.2.1⟩ hx)).1 = M.fanBarycentricAffine x.1
  erw [M.globalFanFaceMap_val_eq_fanBarycentricAffine]
  apply congrArg M.fanBarycentricAffine
  funext v
  by_cases hv : v ∈ M.globalFanFaceVertices f
  · erw [extendFaceCoordinates_of_mem _ _ hv]
    rfl
  · erw [extendFaceCoordinates_of_notMem _ _ hv]
    exact (hx v hv).symm


theorem fan_vertex_on_small {K : IntrinsicTwoComplex} (A : Finset K.realization)
    (w : (EdgeMarking.ofFinset K A).FanVertex) (d : Finset K.Vertex) (hd : d.card ≤ 2)
    (hw : w.1 ∈ K.faceCarrier d) :
    w.1 ∈ A ∨ ∃ v : K.Vertex, w.1.1 = Pi.single v 1 := by
  classical
  let M := EdgeMarking.ofFinset K A
  obtain ⟨f, -, hf⟩ := Finset.mem_biUnion.mp w.2
  have hm : w.1 ∈ M.points := by
    change w.1 ∈ {K.faceCenter f.1, M.edgeIntervalFirst _ f.2.2, M.edgeIntervalSecond _ f.2.2} at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with h | h | h
    · have hs : f.1.1 ⊆ d := by
        intro v hv
        by_contra hn
        have hzero := hw v hn
        rw [h, K.faceCenter_coordinate f.1 hv] at hzero
        norm_num at hzero
      have hc := Finset.card_le_card hs
      rw [K.faces_card _ f.1.2] at hc
      omega
    · rw [h]
      exact ((M.mem_edgeMarks_iff _ _).mp (M.edgeIntervalFirst_mem_edgeMarks _ _)).1
    · rw [h]
      exact ((M.mem_edgeMarks_iff _ _).mp (M.edgeIntervalSecond_mem_edgeMarks _ _)).1
  change w.1 ∈ A ∪ (Finset.univ.image K.edgeFirstPoint) ∪ (Finset.univ.image K.edgeSecondPoint) at hm
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
  rcases hm with (h | ⟨e, he⟩) | ⟨e, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨K.edgeFirst e, congrArg Subtype.val he.symm⟩
  · exact Or.inr ⟨K.edgeSecond e, congrArg Subtype.val he.symm⟩

abbrev X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
  {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}

abbrev On {V : Type} [Fintype V] {F : Finset (Finset V)} (e : Finset V) (x : X V F) :=
  ∀ v ∉ e, x.1 v = 0

abbrev Shape {V U : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (C : Finset (Finset U)) (q : U → X V F) :=
  ∀ s ∈ C, ∃ c ∈ s, (∀ d : Finset V, d.card ≤ 2 → ¬ On d (q c)) ∧
    ∃ e ∈ F.biUnion (fun t ↦ t.powersetCard 2), ∀ w ∈ s, w ≠ c → On e (q w)

abbrev Guarded {V : Type} [Fintype V] [DecidableEq V] (F P : Finset (Finset V)) (A : Finset (X V F)) :=
  ∀ e ∈ F.biUnion (fun t ↦ t.powersetCard 2), e ∉ P →
    ∃ p ∈ A, On e p ∧ ∀ j ∈ e, 0 < p.1 j

abbrev FullSeam {V U : Type} [Fintype V] (F P : Finset (Finset V)) (C : Finset (Finset U))
    (q : U → X V F) :=
  let S (w : U) := ∃ d ∈ P, On d (q w)
  ∀ s ∈ C, (∃ w ∈ s, S w) → ∃ d ∈ P, ∀ w ∈ s, S w → On d (q w)

theorem exterior_subdivision {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (hcard : ∀ t ∈ F, t.card = 3) (A : Finset (X V F))
    (hmarks : ∀ p ∈ A, ∃ e ∈ F.biUnion (fun t ↦ t.powersetCard 2), On e p) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : Finset (Finset W))
      (q : W → X V F) (u : X W C ≃ₜ X V F),
      Function.Injective q ∧ (∀ s ∈ C, s.card = 3) ∧
      (∀ p ∈ A, ∃ w, q w = p ∧ ∃ s ∈ C, w ∈ s) ∧
      (∀ w d, d.card ≤ 2 → On d (q w) → q w ∈ A ∨ ∃ j, (q w).1 = Pi.single j 1) ∧
      (∀ x k, (u x).1 k = ∑ w, x.1 w * (q w).1 k) ∧
      (∀ s ∈ C, ∃ t ∈ F, ∀ x, On s x → On t (u x)) ∧ Shape F C q ∧
      ∀ P : Finset (Finset V), (∀ d ∈ P, d.card ≤ 2) → Guarded F P A → FullSeam F P C q := by
  classical
  let K : IntrinsicTwoComplex := { Vertex := V, faces := F, faces_card := hcard }
  let M : K.EdgeMarking := IntrinsicTwoComplex.EdgeMarking.ofFinset K A
  let L := M.markedFanLocallyFiniteTriangleComplex
  let J := L.compactIntrinsic
  refine ⟨M.FanVertex, J.vertexFintype, J.vertexDecidableEq, J.faces, Subtype.val, M.markedFanHomeomorph,
    Subtype.val_injective, J.faces_card, ?_, fan_vertex_on_small (K := K) A, ?_, M.markedFanSubdivision.subordinate, ?_, ?_⟩
  · intro p hp
    obtain ⟨e, he, hpe⟩ := hmarks p hp
    have hmark : p ∈ M.points := EdgeMarking.subset_points_ofFinset K A hp
    obtain ⟨f, hf⟩ := mark_used M hmark (⟨e, he⟩ : K.Edge) hpe
    let w : M.FanVertex := ⟨p, Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hf⟩⟩
    refine ⟨w, rfl, M.globalFanFaceVertices f, ?_, (M.mem_globalFanFaceVertices_iff f w).mpr hf⟩
    exact L.compactIntrinsic_face_mem f
  · intro x k
    have h := congrFun (fan_eval M x) k
    convert h using 1 <;> first | rfl | (congr 3 <;> exact Subsingleton.elim _ _)
  · intro s hs
    change s ∈ L.compactIntrinsic.faces at hs
    rw [L.compactIntrinsic_faces] at hs
    obtain ⟨f,-,rfl⟩ := Finset.mem_image.mp hs
    change M.FanFace at f
    change ∃ c ∈ M.globalFanFaceVertices f, _
    rw [M.globalFanFaceVertices_eq]
    refine ⟨M.globalFanCenter f, Finset.mem_insert_self .., ?_, (K.faceEdge f.1 f.2.1).1,
      (K.faceEdge f.1 f.2.1).2, ?_⟩
    · intro d hd h
      have hsub : f.1.1 ⊆ d := by
        intro v hv
        by_contra hn
        have hz := h v hn
        change (K.faceCenter f.1).1 v = 0 at hz
        rw [K.faceCenter_coordinate f.1 hv] at hz
        norm_num at hz
      have hle := Finset.card_le_card hsub
      rw [K.faces_card _ f.1.2] at hle
      omega
    · intro w hw hne
      change w ∈ M.globalFanFaceVertices f at hw
      rw [M.globalFanFaceVertices_eq] at hw
      rcases Finset.mem_insert.mp hw with h | hw
      · exact (hne h).elim
      rcases Finset.mem_insert.mp hw with h | hw
      · exact h ▸ M.edgeIntervalFirst_mem_faceCarrier _ _
      have h := Finset.mem_singleton.mp hw
      exact h ▸ M.edgeIntervalSecond_mem_faceCarrier _ _
  · intro P hp guards s hs
    change s ∈ L.compactIntrinsic.faces at hs
    rw [L.compactIntrinsic_faces] at hs
    obtain ⟨f,-,rfl⟩ := Finset.mem_image.mp hs
    change M.FanFace at f
    apply seam_on_fan_face M P hp
    intro e hn
    obtain ⟨p,hp,he,hw⟩ := guards e.1 e.2 hn
    exact ⟨p, EdgeMarking.subset_points_ofFinset K A hp, he, hw⟩
end ExteriorFan


namespace ExteriorFan
open Set Function
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Seam {V : Type} [Fintype V] (F P : Finset (Finset V)) :=
  {p : X V F | ∃ d ∈ P, On d p}
noncomputable def draw {V : Type} [Fintype V] {F : Finset (Finset V)} (k : V → E) (p : X V F) :=
  ∑ i, p.1 i • k i
abbrev Used {Z : Type} (L : Finset (Finset Z)) := {z : Z | ∃ t ∈ L, z ∈ t}

theorem identify_vertices {U Z D : Type} [Fintype U] [Fintype Z]
    (seam : Set U) (k : U → D) (r : Z → D) (hr : Injective r)
    (hk : InjOn k seam) (hex : ∀ u ∈ seam, ∃ z, r z = k u) :
    ∃ (W : Type) (_ : Fintype W) (a : U ↪ W) (b : Z ↪ W),
      ∀ u z, a u = b z ↔ u ∈ seam ∧ k u = r z := by
  classical
  let f (u : seam) := (hex u.1 u.2).choose
  have hf (u : seam) : r (f u) = k u := (hex u.1 u.2).choose_spec
  let W := Sum {u : U // u ∉ seam} Z
  let a (u : U) : W := if h : u ∈ seam then Sum.inr (f ⟨u,h⟩) else Sum.inl ⟨u,h⟩
  have ha : Injective a := by
    intro u v huv
    by_cases hu : u ∈ seam <;> by_cases hv : v ∈ seam <;> simp [a, hu, hv] at huv
    · exact hk hu hv ((hf ⟨u,hu⟩).symm.trans ((congrArg r (Sum.inr.inj huv)).trans (hf ⟨v,hv⟩)))
    · exact congrArg Subtype.val (Sum.inl.inj huv)
  refine ⟨W, inferInstance, ⟨a,ha⟩, ⟨Sum.inr, Sum.inr_injective⟩, ?_⟩
  intro u z
  change a u = Sum.inr z ↔ _
  by_cases hu : u ∈ seam
  · simp only [a, dif_pos hu, hu, true_and]
    exact ⟨fun h ↦ (hf ⟨u,hu⟩).symm.trans (congrArg r (Sum.inr.inj h)),
      fun h ↦ congrArg Sum.inr (hr ((hf ⟨u,hu⟩).trans h))⟩
  · simp [a, hu]

theorem identified_fan {V : Type} [Fintype V] [DecidableEq V] (F P : Finset (Finset V))
    (k : V → E) {Z : Type} [Fintype Z] [DecidableEq Z] (r : Z → E) (L : Finset (Finset Z))
    (hc : ∀ t ∈ F, t.card = 3)
    (hp : ∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t)
    (hr : Injective r) (hi : InjOn (draw k) (Seam F P))
    (hold : ∀ p ∈ Seam F P, ∀ i, p.1 = Pi.single i 1 → ∃ z ∈ Used L, r z = k i)
    (extra : Finset (X V F))
    (hx : ∀ p ∈ extra, p ∉ Seam F P ∧ ∃ e ∈ F.biUnion (fun t ↦ t.powersetCard 2), On e p) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (C : Finset (Finset U))
      (q : U → X V F) (u : X U C ≃ₜ X V F) (W : Type) (_ : Fintype W)
      (a : U ↪ W) (b : Z ↪ W),
      Injective q ∧ (∀ s ∈ C, s.card = 3) ∧
      (∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j) ∧
      (∀ s ∈ C, ∃ t ∈ F, ∀ x, On s x → On t (u x)) ∧
      Shape F C q ∧ (Guarded F P extra → FullSeam F P C q) ∧
      (∀ p ∈ extra, ∃ w, q w = p ∧ ∃ s ∈ C, w ∈ s) ∧
      (∀ w z, a w = b z ↔ q w ∈ Seam F P ∧ draw k (q w) = r z) ∧
      (∀ w, q w ∈ Seam F P → ∃ z ∈ Used L, a w = b z) ∧
      (∀ p ∈ Seam F P, ∀ z ∈ Used L, draw k p = r z →
        ∃ w, q w = p ∧ a w = b z ∧ ∃ s ∈ C, w ∈ s) := by
  classical
  let Y := Seam F P ∩ draw k ⁻¹' (r '' Used L)
  have hfin : Y.Finite := Set.Finite.of_injOn (f := draw k) (s := Y) (t := r '' Used L) (fun _ hy ↦ hy.2) (hi.mono (inter_subset_left ..))
    ((Set.toFinite (Used L)).image r)
  let A := extra ∪ hfin.toFinset
  have hA (p : X V F) : p ∈ A ↔ p ∈ extra ∨ p ∈ Y := by simp [A]
  have hmarks (p : X V F) (h : p ∈ A) :
      ∃ e ∈ F.biUnion (fun t ↦ t.powersetCard 2), On e p := by
    rcases (hA p).mp h with hx' | hy
    · exact (hx p hx').2
    obtain ⟨d, hd, hpd⟩ := hy.1
    obtain ⟨-, hdc, t, ht, hdt⟩ := hp d hd
    have ht' := hc t ht
    obtain ⟨e, hde, het, hec⟩ := Finset.exists_subsuperset_card_eq hdt hdc (by omega)
    exact ⟨e, Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_powersetCard.mpr ⟨het,hec⟩⟩,
      fun j hj ↦ hpd j (fun h ↦ hj (hde h))⟩
  obtain ⟨U, iu, du, C, q, u, hq, hC, hused, hkind, heval, hsub, hshape, hfull⟩ :=
    exterior_subdivision F hc A hmarks
  let S : Set U := q ⁻¹' Seam F P
  have hex (w : U) (hw : w ∈ S) : ∃ z ∈ Used L, r z = draw k (q w) := by
    obtain ⟨d, hd, hwd⟩ := (show q w ∈ Seam F P from hw)
    rcases hkind w d (hp d hd).2.1 hwd with hm | ⟨i, hcoord⟩
    · rcases (hA _).mp hm with he | hy
      · exact ((hx _ he).1 hw).elim
      · obtain ⟨z, hz, h⟩ := hy.2
        exact ⟨z,hz,h⟩
    · obtain ⟨z, hz', hz⟩ := hold _ hw i hcoord
      refine ⟨z, hz', ?_⟩
      simpa [draw, hcoord] using hz
  have hinj : InjOn (fun w ↦ draw k (q w)) S := fun _ ha _ hb h ↦ hq (hi ha hb h)
  obtain ⟨W, iW, a, b, hid⟩ := identify_vertices S (fun w ↦ draw k (q w)) r hr hinj (fun w hw ↦ let ⟨z,_,h⟩ := hex w hw; ⟨z,h⟩)
  refine ⟨U,iu,du,C,q,u,W,iW,a,b,hq,hC,heval,hsub,hshape,?_,?_,hid,?_,?_⟩
  · intro guards
    apply hfull P (fun d hd ↦ (hp d hd).2.1)
    intro e he hn
    obtain ⟨p,hp,he,hpos⟩ := guards e he hn
    exact ⟨p, (hA p).mpr (Or.inl hp), he, hpos⟩
  · exact fun p h ↦ hused p ((hA p).mpr (Or.inl h))
  · intro w hw
    obtain ⟨z,hz,h⟩ := hex w hw
    exact ⟨z,hz,(hid w z).mpr ⟨hw,h.symm⟩⟩
  · intro p hs z hz he
    have hmem : p ∈ Y := ⟨hs, z,hz,he.symm⟩
    obtain ⟨w, hw, hused'⟩ := hused p ((hA p).mpr (Or.inr hmem))
    exact ⟨w,hw,(hid w z).mpr ⟨show q w ∈ Seam F P by simpa only [hw] using hs, by simpa only [hw] using he⟩,hused'⟩

end ExteriorFan


namespace ExteriorFan

theorem exteriorGuards {V : Type} [Fintype V] [DecidableEq V]
    (F P : Finset (Finset V)) (hp : ∀ d ∈ P, d.card ≤ 2) :
    ∃ (A : Finset (X V F)),
    (∀ p ∈ A, (¬∃ d ∈ P, On d p) ∧
        ∃ e ∈ F.biUnion (fun t ↦ t.powersetCard 2), On e p) ∧
    (∀ e ∈ F.biUnion (fun t ↦ t.powersetCard 2), e ∉ P →
      ∃ p ∈ A, On e p ∧ ∀ j ∈ e, 0 < p.1 j) := by
  classical
  let edges := F.biUnion (fun t ↦ t.powersetCard 2)
  let unmarked := edges \ P
  have data (e : {e // e ∈ unmarked}) :
      ∃ p : X V F, On e.1 p ∧ ∀ j ∈ e.1, 0 < p.1 j := by
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp e.2).1
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp het
    let p (j : V) : ℝ := if j ∈ e.1 then 1/2 else 0
    have hsum : ∑ j, p j = 1 := by
      simp [p, Finset.sum_ite_mem, hc]
    have hon (j : V) (hj : j ∉ e.1) : p j = 0 := by simp [p,hj]
    refine ⟨⟨p, ⟨fun j ↦ by dsimp [p]; split <;> norm_num, hsum⟩,
      ⟨t,ht,fun j hj ↦ hon j (fun h ↦ hj (hsub h))⟩⟩, hon, ?_⟩
    intro j hj
    change 0 < p j
    simp [p,hj]
  let point (e : {e // e ∈ unmarked}) := (data e).choose
  have spec (e : {e // e ∈ unmarked}) := (data e).choose_spec
  let A := Finset.univ.image point
  refine ⟨A, ?_, ?_⟩
  · intro p hp'
    obtain ⟨e,-,rfl⟩ := Finset.mem_image.mp hp'
    have he := Finset.mem_sdiff.mp e.2
    refine ⟨?_, e.1, he.1, (spec e).1⟩
    rintro ⟨d,hd,hon⟩
    have hsub : e.1 ⊆ d := by
      intro j hj
      by_contra hn
      exact (ne_of_gt ((spec e).2 j hj)) (hon j hn)
    have hc : e.1.card = 2 := by
      obtain ⟨t,-,he'⟩ := Finset.mem_biUnion.mp he.1
      exact (Finset.mem_powersetCard.mp he').2
    have heq := Finset.eq_of_subset_of_card_le hsub (by simpa only [hc] using hp d hd)
    exact he.2 (heq ▸ hd)
  · intro e he hn
    let z : {e // e ∈ unmarked} := ⟨e,Finset.mem_sdiff.mpr ⟨he,hn⟩⟩
    exact ⟨point z, Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩, spec z⟩
end ExteriorFan


namespace ExteriorFan
abbrev Reg {U : Type} [Fintype U] (C : Finset (Finset U)) (B : Set (X U C)) :=
  ∀ s ∈ C, ∃ d ⊆ s, d.card ≤ 2 ∧ ∀ x : X U C, On s x → (x ∈ B ↔ On d x)

theorem regular_exterior {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (F : Finset (Finset V)) (C : Finset (Finset U)) (q : U → X V F) (u : X U C ≃ₜ X V F)
    (heval : ∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j)
    (hsub : ∀ s ∈ C, ∃ t ∈ F, ∀ x, On s x → On t (u x))
    (shape : Shape F C q) (hcard : ∀ s ∈ C, s.card = 3)
    (B : Set (X V F)) (hB : Reg F B) : Reg C (u ⁻¹' B) := by
  classical
  intro s hs
  obtain ⟨t,ht,hxt⟩ := hsub s hs
  obtain ⟨d,-,hd,hxd⟩ := hB t ht
  let b := s.filter fun w ↦ On d (q w)
  have hbs : b ⊆ s := Finset.filter_subset _ _
  have hcard' : b.card ≤ 2 := by
    obtain ⟨c,hc,hc',-⟩ := shape s hs
    have hne : b ≠ s := by
      intro h
      have hb : c ∈ b := h ▸ hc
      exact hc' d hd (Finset.mem_filter.mp hb).2
    have hlt := Finset.card_lt_card (lt_of_le_of_ne hbs hne)
    rw [hcard s hs] at hlt
    omega
  refine ⟨b,hbs,hcard',?_⟩
  intro x hx
  change u x ∈ B ↔ _
  rw [hxd (u x) (hxt x hx)]
  constructor
  · intro hu w hw
    by_cases hws : w ∈ s
    · have hn : ¬On d (q w) := fun h ↦ hw (Finset.mem_filter.mpr ⟨hws,h⟩)
      obtain ⟨j,hj,hnj⟩ : ∃ j ∉ d, (q w).1 j ≠ 0 := by
        by_contra! h
        exact hn h
      have hz := hu j hj
      rw [heval] at hz
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (x.2.1.1 i) ((q i).2.1.1 j))).mp hz w (Finset.mem_univ _)
      exact (mul_eq_zero.mp hzero).resolve_right hnj
    · exact hx w hws
  · intro hb j hj
    rw [heval]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hwb : w ∈ b
    · rw [(Finset.mem_filter.mp hwb).2 j hj, mul_zero]
    · rw [hb w hwb, zero_mul]
end ExteriorFan


namespace ExteriorFan
open Set Function

theorem matchedExterior {V : Type} [Fintype V] [DecidableEq V] (F P : Finset (Finset V))
    (k : V → E) (B : Set (X V F)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (r : Z → E) (L : Finset (Finset Z))
    (hc : ∀ t ∈ F, t.card = 3) (hp : ∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t)
    (hB : Reg F B) (hr : Injective r) (hi : InjOn (draw k) (Seam F P))
    (hold : ∀ p ∈ Seam F P, ∀ i, p.1 = Pi.single i 1 → ∃ z ∈ Used L, r z = k i) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (C : Finset (Finset U))
      (q : U → X V F) (u : X U C ≃ₜ X V F) (W : Type) (_ : Fintype W)
      (a : U ↪ W) (b : Z ↪ W),
      Injective q ∧ (∀ s ∈ C, s.card = 3) ∧ (∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j) ∧
      Reg C (u ⁻¹' B) ∧ FullSeam F P C q ∧
      (∀ w z, a w = b z ↔ q w ∈ Seam F P ∧ draw k (q w) = r z) ∧
      (∀ w, q w ∈ Seam F P → ∃ z ∈ Used L, a w = b z) ∧
      (∀ p ∈ Seam F P, ∀ z ∈ Used L, draw k p = r z →
        ∃ w, q w = p ∧ a w = b z ∧ ∃ s ∈ C, w ∈ s) := by
  obtain ⟨A, ha, hg⟩ := exteriorGuards F P (fun d hd ↦ (hp d hd).2.1)
  obtain ⟨U,fu,du,C,q,u,W,fw,a,b,hq,hC,hev,hsub,shape,full,_,hnode,hall,hmap⟩ :=
    identified_fan F P k r L hc hp hr hi hold A ha
  exact ⟨U,fu,du,C,q,u,W,fw,a,b,hq,hC,hev,regular_exterior F C q u hev hsub shape hC B hB,
    full hg,hnode,hall,hmap⟩
end ExteriorFan


theorem CombinedFanProof1 : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro V Z vf vd zf zd F P k B r L
  exact ExteriorFan.matchedExterior F P k B r L


/-! Outside and inside barycentric measures on a marked edge have the same support positions, hence the same coordinates under the two vertex injections. -/


namespace CommonLineMesh
open Set

/-- Two segments from a graph with no vertices inside either edge coincide whenever their
relative interiors meet. The endpoints may coincide on a degenerate edge. -/
theorem interval_eq_of_shared_relative_interior {a b c d t : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : a ∉ Ioo c d) (hb : b ∉ Ioo c d) (hc : c ∉ Ioo a b) (hd : d ∉ Ioo a b)
    (hA : (a = b ∧ t = a) ∨ t ∈ Ioo a b)
    (hB : (c = d ∧ t = c) ∨ t ∈ Ioo c d) : a = c ∧ b = d := by
  rcases hA with ⟨hab', ha'⟩ | ⟨hat,htb⟩
  · subst b
    subst t
    rcases hB with ⟨rfl,rfl⟩ | hm
    · exact ⟨rfl,rfl⟩
    · exact (ha hm).elim
  · rcases hB with ⟨hcd', htc⟩ | ⟨hct,htd⟩
    · subst d
      subst c
      exact (hc ⟨hat,htb⟩).elim
    · constructor
      · apply le_antisymm
        · by_contra! h
          exact ha ⟨h,hat.trans htd⟩
        · by_contra! h
          exact hc ⟨h,hct.trans htb⟩
      · apply le_antisymm
        · by_contra! h
          exact hd ⟨hat.trans htd,h⟩
        · by_contra! h
          exact hb ⟨hct.trans htb,h⟩

theorem normalized_sum_relInterior {I : Type} [Fintype I] (x : I → ℝ) (loc : I → ℝ)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    ∃ i j, 0 < x i ∧ 0 < x j ∧
      (∀ k, 0 < x k → loc i ≤ loc k ∧ loc k ≤ loc j) ∧
      ((loc i = loc j ∧ ∑ k, x k * loc k = loc i) ∨
        ∑ k, x k * loc k ∈ Ioo (loc i) (loc j)) := by
  classical
  let s := Finset.univ.filter fun i ↦ 0 < x i
  have hs : s.Nonempty := by
    by_contra! h
    have hz : ∀ i, x i = 0 := by
      intro i
      by_contra hn
      have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (h0 i) (Ne.symm hn)⟩
      simpa [h] using hi
    simp [hz] at h1
  obtain ⟨i, hi, hlow⟩ := s.exists_min_image loc hs
  obtain ⟨j, hj, hhigh⟩ := s.exists_max_image loc hs
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hrange (k) (hk : 0 < x k) := And.intro
    (hlow k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
    (hhigh k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
  refine ⟨i,j,hi',hj',hrange,?_⟩
  have low (k) : x k * loc i ≤ x k * loc k := by
    rcases eq_or_lt_of_le (h0 k) with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (hrange k h).1 (h0 k)
  have high (k) : x k * loc k ≤ x k * loc j := by
    rcases eq_or_lt_of_le (h0 k) with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (hrange k h).2 (h0 k)
  have cst (z : ℝ) : ∑ k, x k * z = z := by rw [← Finset.sum_mul, h1, one_mul]
  by_cases heq : loc i = loc j
  · left
    refine ⟨heq, le_antisymm ?_ ?_⟩
    · calc
        _ ≤ ∑ k, x k * loc j := Finset.sum_le_sum fun k _ ↦ high k
        _ = loc i := (cst _).trans heq.symm
    · exact (cst _).symm.le.trans (Finset.sum_le_sum fun k _ ↦ low k)
  · have hlt := lt_of_le_of_ne (hlow j hj) heq
    right
    constructor
    · rw [← cst (loc i)]
      exact Finset.sum_lt_sum (fun k _ ↦ low k)
        ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left hlt hj'⟩
    · rw [← cst (loc j)]
      exact Finset.sum_lt_sum (fun k _ ↦ high k)
        ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left hlt hi'⟩

theorem same_support_positions {I J : Type} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) (p : I → ℝ) (q : J → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1)
    (eqmean : ∑ i, x i * p i = ∑ j, y j * q j)
    (xgap : ∀ i i' j, 0 < x i → 0 < x i' → 0 < y j → q j ∉ Ioo (p i) (p i'))
    (ygap : ∀ j j' i, 0 < y j → 0 < y j' → 0 < x i → p i ∉ Ioo (q j) (q j')) :
    ∀ j, 0 < y j → ∃ i, 0 < x i ∧ p i = q j := by
  obtain ⟨i,i',hi,hi',xb,xa⟩ := normalized_sum_relInterior x p hx0 hx1
  obtain ⟨j,j',hj,hj',yb,ya⟩ := normalized_sum_relInterior y q hy0 hy1
  rw [← eqmean] at ya
  obtain ⟨lo,up⟩ := interval_eq_of_shared_relative_interior (xb i' hi').1 (yb j' hj').1
    (ygap j j' i hj hj' hi) (ygap j j' i' hj hj' hi')
    (xgap i i' j hi hi' hj) (xgap i i' j' hi hi' hj') xa ya
  intro k hk
  by_cases he : p i = q k
  · exact ⟨i,hi,he⟩
  · refine ⟨i',hi',?_⟩
    by_contra hn
    apply xgap i i' k hi hi' hk
    exact ⟨lt_of_le_of_ne (lo.le.trans (yb k hk).1) he,
      lt_of_le_of_ne ((yb k hk).2.trans up.ge) (Ne.symm hn)⟩

end CommonLineMesh


open Set Function
namespace Matching2D
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
    {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
abbrev On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
abbrev S {V : Type} [Fintype V] F (P : Finset (Finset V)) := {x : X V F | ∃ d ∈ P, On d x}
noncomputable def g {V : Type} [Fintype V] (k : V → E) {F} (x : X V F) := ∑ i, x.1 i • k i
noncomputable def push {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) (w : W) := ∑ i, if e i = w then x i else 0
abbrev Used {Z : Type} (L : Finset (Finset Z)) := {z | ∃ t ∈ L, z ∈ t}

theorem push_at {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) (v : V) :
    push e x (e v) = x v := by
  classical
  simp [push, e.injective.eq_iff]

theorem push_off {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ)
    {w : W} (h : ¬∃ v, e v = w) : push e x w = 0 :=
  Finset.sum_eq_zero fun v _ ↦ if_neg (fun hv ↦ h ⟨v,hv⟩)

theorem push_eval {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (a : V ↪ W) (x : V → ℝ) (r : W → E) :
    ∑ w, push a x w • r w = ∑ v, x v • r (a v) := by
  simp only [push, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [ite_smul]

theorem nested_eval {V U : Type} [Fintype V] [Fintype U] {F : Finset (Finset V)}
    (k : V → E) (q : U → X V F) (p : X V F) (x : U → ℝ)
    (he : ∀ j, p.1 j = ∑ w, x w * (q w).1 j) :
    g k p = ∑ w, x w • g k (q w) := by
  simp only [g, he, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem forward {V Z U W : Type} [Fintype V] [Fintype Z] [Fintype U] [DecidableEq W]
    (F P : Finset (Finset V)) (k : V → E) (r : Z → E) (L : Finset (Finset Z))
    (C : Finset (Finset U)) (q : U → X V F) (u : X U C ≃ₜ X V F) (a : U ↪ W) (b : Z ↪ W)
    (he : ∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j)
    (full : ∀ s ∈ C, (∃ w ∈ s, q w ∈ S F P) → ∃ d ∈ P, ∀ w ∈ s, q w ∈ S F P → On d (q w))
    (nodes : ∀ w z, a w = b z ↔ q w ∈ S F P ∧ g k (q w) = r z)
    (x : X U C) (y : X Z L) (same : push a x.1 = push b y.1) : u x ∈ S F P ∧ g k (u x) = g r y := by
  classical
  let M := (Finset.univ.image a) ∪ (Finset.univ.image b)
  let A : U ↪ M := ⟨fun w ↦ ⟨a w, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩)⟩,
    fun w w' h ↦ a.injective (congrArg Subtype.val h)⟩
  let B : Z ↪ M := ⟨fun z ↦ ⟨b z, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)⟩,
    fun z z' h ↦ b.injective (congrArg Subtype.val h)⟩
  have same' : push A x.1 = push B y.1 := by
    funext w
    change (∑ i, if A i = w then x.1 i else 0) = ∑ j, if B j = w then y.1 j else 0
    have ha (i) : A i = w ↔ a i = w.1 := Subtype.ext_iff
    have hb (j) : B j = w ↔ b j = w.1 := Subtype.ext_iff
    simp only [ha,hb]
    exact congrFun same w.1
  have matched (w : U) (hw : x.1 w ≠ 0) : ∃ z, A w = B z := by
    by_contra! h
    have ht := congrFun same' (A w)
    rw [push_at, push_off _ _ (fun ⟨z,hz⟩ ↦ h z hz.symm)] at ht
    exact hw ht
  have hwseam (w : U) (hw : x.1 w ≠ 0) : q w ∈ S F P := by
    obtain ⟨z,h⟩ := matched w hw
    exact ((nodes w z).mp (congrArg Subtype.val h)).1
  obtain ⟨s,hs,hx⟩ := x.2.2
  obtain ⟨w,hw⟩ : ∃ w, x.1 w ≠ 0 := by
    by_contra! h
    have hone := x.2.1.2
    simp [h] at hone
  obtain ⟨d,hd,hdw⟩ := full s hs ⟨w, not_imp_comm.mp (hx w) hw, hwseam w hw⟩
  constructor
  · refine ⟨d,hd,?_⟩
    intro j hj
    rw [he]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hh : x.1 i = 0
    · simp [hh]
    · rw [hdw i (not_imp_comm.mp (hx i) hh) (hwseam i hh) j hj,mul_zero]
  · let T (w : M) := if h : ∃ z, B z = w then r h.choose else 0
    have hb (z : Z) : T (B z) = r z := by
      have hh : ∃ z', B z' = B z := ⟨z,rfl⟩
      simp only [T,dif_pos hh]
      exact congrArg r (B.injective hh.choose_spec)
    calc
      g k (u x) = ∑ w, x.1 w • g k (q w) := nested_eval k q _ _ (he x)
      _ = ∑ w, x.1 w • T (A w) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hh : x.1 w = 0
        · simp [hh]
        · obtain ⟨z,h⟩ := matched w hh
          rw [h, hb]
          exact congrArg _ ((nodes w z).mp (congrArg Subtype.val h)).2
      _ = ∑ w, push A x.1 w • T w := (push_eval A _ _).symm
      _ = ∑ w, push B y.1 w • T w := by rw [same']
      _ = ∑ z, y.1 z • T (B z) := push_eval B _ _
      _ = g r y := by simp only [g,hb]

end Matching2D


namespace Matching2D
open Set Function
noncomputable def evalM {I D : Type} [Fintype I] [AddCommGroup D] [Module ℝ D]
    (p : I → D) {C : Finset (Finset I)} (x : X I C) := ∑ i, x.1 i • p i

noncomputable def atom {I : Type} [Fintype I] [DecidableEq I] {C : Finset (Finset I)}
    {v : I} (h : v ∈ Used C) : X I C := by
  refine ⟨Pi.single v 1,single_mem_stdSimplex ℝ v,?_⟩
  obtain ⟨s,hs,hv⟩ := h
  refine ⟨s,hs,?_⟩
  intro j hj
  have hne : j ≠ v := fun h ↦ hj (h ▸ hv)
  simp [hne]

theorem atom_eval {I D : Type} [Fintype I] [DecidableEq I] [AddCommGroup D] [Module ℝ D]
    (p : I → D) {C : Finset (Finset I)} {v : I} (h : v ∈ Used C) :
    evalM p (atom h) = p v := by
  classical
  simp [evalM,atom]

noncomputable def edgePoint {I : Type} [Fintype I] [DecidableEq I] {C : Finset (Finset I)}
    {t : Finset I} (ht : t ∈ C) {v w : I} (hv : v ∈ t) (hw : w ∈ t)
    (l : ℝ) (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) : X I C := by
  let z (i : I) := (1-l)*(Pi.single v 1 : I → ℝ) i + l*(Pi.single w 1 : I → ℝ) i
  refine ⟨z,⟨?_,?_⟩,t,ht,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl₁) ((single_mem_stdSimplex ℝ v).1 i))
      (mul_nonneg hl₀ ((single_mem_stdSimplex ℝ w).1 i))
  · simp [z,Finset.sum_add_distrib,← Finset.mul_sum]
  · intro i hi
    have hiv : i ≠ v := fun h ↦ hi (h ▸ hv)
    have hiw : i ≠ w := fun h ↦ hi (h ▸ hw)
    simp [z,hiv,hiw]

theorem edge_eval {I D : Type} [Fintype I] [DecidableEq I] [AddCommGroup D] [Module ℝ D]
    (p : I → D) {C : Finset (Finset I)} {t : Finset I} (ht : t ∈ C)
    {v w : I} (hv : v ∈ t) (hw : w ∈ t) (l : ℝ) (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) :
    evalM p (edgePoint ht hv hw l hl₀ hl₁) = (1-l) • p v + l • p w := by
  classical
  simp [evalM,edgePoint,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]

theorem no_vertex_inside_edge {I D : Type} [Fintype I] [DecidableEq I] [AddCommGroup D] [Module ℝ D]
    (p : I → D) {C : Finset (Finset I)} (hinj : Injective (evalM p (C := C)))
    {t : Finset I} (ht : t ∈ C) {v w : I} (hv : v ∈ t) (hw : w ∈ t) (hne : v ≠ w)
    {i : I} (hi : i ∈ Used C) {l : ℝ} (hlo : 0 < l) (hhi : l < 1) :
    p i ≠ (1-l) • p v + l • p w := by
  classical
  intro h
  have hh := hinj ((atom_eval p hi).trans (h.trans (edge_eval p ht hv hw l hlo.le hhi.le).symm))
  by_cases eq : v = i
  · subst i
    have hc := congrArg (fun x : X I C ↦ x.1 w) hh
    simp [atom,edgePoint,hne,Ne.symm hne] at hc
    linarith
  · have hc := congrArg (fun x : X I C ↦ x.1 v) hh
    simp [atom,edgePoint,hne,eq] at hc
    linarith
end Matching2D


open Set Function
namespace Matching2D

theorem pair_of_small {I : Type} [DecidableEq I] {d : Finset I}
    (hne : d.Nonempty) (hcard : d.card ≤ 2) : ∃ i j, d = {i,j} := by
  by_cases h : d.card = 2
  · obtain ⟨i,j,_,h⟩ := Finset.card_eq_two.mp h
    exact ⟨i,j,h⟩
  · obtain ⟨i,hi⟩ := hne
    have heq : d = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun j hj ↦ (Finset.card_le_one.mp (by omega)) j hj i hi⟩
    exact ⟨i,i,by simpa using heq⟩

theorem exists_segment_coordinate (a b : E) :
    ∃ j : Fin 2, Set.InjOn (fun v : E ↦ v j) (segment ℝ a b) := by
  by_cases hab : a = b
  · subst b
    exact ⟨0,by simp⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, a j ≠ b j := by
    by_contra! h
    exact hab (by ext i; exact h i)
  refine ⟨j,?_⟩
  intro v hv w hw heq
  rw [segment_eq_image] at hv hw
  obtain ⟨s,_,rfl⟩ := hv
  obtain ⟨t,_,rfl⟩ := hw
  change ((1-s) • a + s • b) j = ((1-t) • a + t • b) j at heq
  simp only [PiLp.add_apply, PiLp.smul_apply,smul_eq_mul] at heq
  have hd : (s-t)*(a j-b j) = 0 := by linarith
  have hst : s = t := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hj))
  rw [hst]

theorem draw_of_pair {I : Type} [Fintype I] [DecidableEq I] {C : Finset (Finset I)}
    (p : I → E) (x : X I C) (i j : I) (h : On {i,j} x) :
    g p x ∈ segment ℝ (p i) (p j) := by
  classical
  let t : Finset I := {i,j}
  have hs : ∑ w ∈ t, x.1 w = 1 := (Finset.sum_subset (Finset.subset_univ t) (fun w _ hw ↦ h w hw)).trans x.2.1.2
  have hg : g p x = ∑ w ∈ t, x.1 w • p w := (Finset.sum_subset (Finset.subset_univ t)
    (fun w _ hw ↦ by rw [h w hw,zero_smul])).symm
  rw [hg, ← Finset.centerMass_eq_of_sum_1 _ _ hs, ← convexHull_pair]
  apply Finset.centerMass_mem_convexHull t (fun w _ ↦ x.2.1.1 w) (by rw [hs]; norm_num)
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · simp
  · have he := Finset.mem_singleton.mp hw
    simp [he]

theorem lift_pair {I : Type} [Fintype I] [DecidableEq I] {C : Finset (Finset I)}
    (p : I → E) (i j : I) {s : Finset I} (hs : s ∈ C) (hi : i ∈ s) (hj : j ∈ s)
    {z : E} (hz : z ∈ segment ℝ (p i) (p j)) :
    ∃ x : X I C, On {i,j} x ∧ g p x = z := by
  rw [segment_eq_image] at hz
  obtain ⟨l, ⟨hl₀,hl₁⟩, rfl⟩ := hz
  refine ⟨edgePoint hs hi hj l hl₀ hl₁,?_,edge_eval p hs hi hj l hl₀ hl₁⟩
  intro v hv
  have hv' : v ≠ i ∧ v ≠ j := by simpa using hv
  simp [edgePoint,hv'.1,hv'.2]

theorem segment_interpolate {a b p q z : E} {j : Fin 2}
    (hcoord : InjOn (fun v : E ↦ v j) (segment ℝ a b))
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) (hz : z ∈ segment ℝ a b)
    (hlo : p j < z j) (hhi : z j < q j) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ z = (1-l) • p + l • q := by
  let l := (z j-p j)/(q j-p j)
  have hpos := sub_pos.mpr (hlo.trans hhi)
  have hl : 0 < l := div_pos (sub_pos.mpr hlo) hpos
  have hl' : l < 1 := (div_lt_one hpos).mpr (by linarith)
  refine ⟨l,hl,hl',hcoord hz ((convex_segment (𝕜 := ℝ) a b) hp hq (sub_nonneg.mpr hl'.le) hl.le (sub_add_cancel _ _)) ?_⟩
  change z j = ((1-l) • p + l • q) j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp [l]
  field_simp [hpos.ne']
  ring
end Matching2D


namespace Matching2D
open Set Function

theorem lift_coords {U Z W : Type} [Fintype U] [Fintype Z] [DecidableEq W]
    (a : U ↪ W) (b : Z ↪ W) {C : Finset (Finset U)} {L : Finset (Finset Z)}
    (s : Finset U) (hs : s ∈ C) (y : X Z L)
    (matched : ∀ z, y.1 z ≠ 0 → ∃ w ∈ s, a w = b z) :
    ∃ x : X U C, push a x.1 = push b y.1 := by
  classical
  let f (w : U) := push b y.1 (a w)
  have nonneg (w) : 0 ≤ f w := by
    apply Finset.sum_nonneg
    intro z _
    split <;> first | exact y.2.1.1 z | exact le_rfl
  have sum : ∑ w, f w = 1 := by
    calc
      ∑ w, f w = ∑ z, ∑ w, if b z = a w then y.1 z else 0 := Finset.sum_comm
      _ = ∑ z, y.1 z := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : y.1 z = 0
        · simp [hz]
        · obtain ⟨v,_,h⟩ := matched z hz
          simp only [← h,a.injective.eq_iff]
          simp
      _ = 1 := y.2.1.2
  have supp (w) (hw : w ∉ s) : f w = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : y.1 z = 0
    · simp [hz]
    · obtain ⟨v,hv,h⟩ := matched z hz
      apply if_neg
      intro hb
      have hvw : v = w := a.injective (h.trans hb)
      exact hw (hvw ▸ hv)
  let x : X U C := ⟨f, ⟨nonneg,sum⟩, s,hs,supp⟩
  refine ⟨x,?_⟩
  funext w
  by_cases h : ∃ v, a v = w
  · obtain ⟨v,rfl⟩ := h
    rw [push_at]
  · rw [push_off a x.1 h]
    symm
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : y.1 z = 0
    · simp [hz]
    · obtain ⟨v,_,hv⟩ := matched z hz
      exact if_neg (fun hb ↦ h ⟨v,hv.trans hb⟩)

end Matching2D


namespace Matching2D
open Set Function

noncomputable def mix {V : Type} [Fintype V] {F : Finset (Finset V)} {s : Finset V}
    (hs : s ∈ F) (a b : X V F) (ha : On s a) (hb : On s b) (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) : X V F :=
  ⟨(1-l) • a.1 + l • b.1, (convex_stdSimplex ℝ V) a.2.1 b.2.1 (sub_nonneg.mpr hu) hl (sub_add_cancel _ _),
    ⟨s, hs, fun j hj ↦ by simp [ha j hj,hb j hj]⟩⟩

theorem mix_in {V : Type} [Fintype V] {F : Finset (Finset V)} {s d : Finset V} (hs : s ∈ F)
    (a b : X V F) (ha : On s a) (hb : On s b) (hda : On d a) (hdb : On d b)
    (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) : On d (mix hs a b ha hb l hl hu) := by
  intro j hj
  simp [mix,hda j hj,hdb j hj]

theorem mix_draw {V : Type} [Fintype V] {F : Finset (Finset V)} {s : Finset V} (hs : s ∈ F)
    (k : V → E) (a b : X V F) (ha : On s a) (hb : On s b)
    (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) :
    g k (mix hs a b ha hb l hl hu) = (1-l) • g k a + l • g k b := by
  simp [g,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem evalQ_eq {U V : Type} [Fintype U] [Fintype V] {F : Finset (Finset V)}
    {C : Finset (Finset U)} (q : U → X V F) (u : X U C ≃ₜ X V F)
    (he : ∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j) (x : X U C) :
    evalM (fun w ↦ (q w).1) x = (u x).1 := by
  funext j
  simp only [evalM,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he]

theorem vertex_on {U V : Type} [Fintype U] [Fintype V] {F : Finset (Finset V)}
    {C : Finset (Finset U)} (q : U → X V F) (u : X U C ≃ₜ X V F)
    (he : ∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j) (x : X U C) (d : Finset V)
    (h : On d (u x)) (w : U) (hw : 0 < x.1 w) : On d (q w) := by
  intro j hj
  have hz := h j hj
  rw [he] at hz
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (x.2.1.1 i) ((q i).2.1.1 j))).mp hz w (Finset.mem_univ _)
  exact (mul_eq_zero.mp hprod).resolve_left hw.ne'

end Matching2D


namespace Matching2D
open Set Function

theorem backward {V Z U W : Type} [Fintype V] [Fintype Z] [Fintype U] [DecidableEq W]
    (F P : Finset (Finset V)) (k : V → E) (r : Z → E) (L : Finset (Finset Z))
    (C : Finset (Finset U)) (q : U → X V F) (u : X U C ≃ₜ X V F) (a : U ↪ W) (b : Z ↪ W)
    (hP : ∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t)
    (unique : InjOn (g k) (S F P)) (hinj : Injective (g r (F := L)))
    (he : ∀ x j, (u x).1 j = ∑ w, x.1 w * (q w).1 j)
    (full : ∀ s ∈ C, (∃ w ∈ s, q w ∈ S F P) → ∃ d ∈ P, ∀ w ∈ s, q w ∈ S F P → On d (q w))
    (nodes : ∀ w z, a w = b z ↔ q w ∈ S F P ∧ g k (q w) = r z)
    (total : ∀ w, q w ∈ S F P → ∃ z ∈ Used L, a w = b z)
    (hits : ∀ p ∈ S F P, ∀ z ∈ Used L, g k p = r z → ∃ w, q w = p ∧ a w = b z ∧ ∃ s ∈ C, w ∈ s)
    (lines : ∀ i j (y : X Z L), g r y ∈ segment ℝ (k i) (k j) →
      ∀ z, y.1 z ≠ 0 → r z ∈ segment ℝ (k i) (k j))
    (x : X U C) (y : X Z L) (hx : u x ∈ S F P) (xy : g k (u x) = g r y) :
    push a x.1 = push b y.1 := by
  classical
  obtain ⟨d,hd,hxd⟩ := hx
  obtain ⟨hdn,hdc,t₀,ht₀,hdt⟩ := hP d hd
  obtain ⟨i,j,rfl⟩ := pair_of_small hdn hdc
  obtain ⟨s,hs,hxs⟩ := x.2.2
  obtain ⟨t,ht,hyt⟩ := y.2.2
  let p (w : U) := g k (q w)
  have xo (w) (hw : 0 < x.1 w) := vertex_on q u he x {i,j} hxd w hw
  have xs (w) (hw : 0 < x.1 w) : w ∈ s := not_imp_comm.mp (hxs w) hw.ne'
  have ys (z) (hz : 0 < y.1 z) : z ∈ t := not_imp_comm.mp (hyt z) hz.ne'
  let seg := segment ℝ (k i) (k j)
  have xp (w) (hw : 0 < x.1 w) : p w ∈ seg := draw_of_pair k _ i j (xo w hw)
  have yp (z) (hz : 0 < y.1 z) : r z ∈ seg :=
    lines i j y (xy ▸ draw_of_pair k _ i j hxd) z hz.ne'
  have pre (z) (hz : 0 < y.1 z) :
      ∃ w ∈ Used C, On {i,j} (q w) ∧ p w = r z := by
    obtain ⟨pt,hpt,hdraw⟩ := lift_pair k i j ht₀ (hdt (by simp)) (hdt (by simp)) (yp z hz)
    obtain ⟨w,hw,_,hwused⟩ := hits pt ⟨_,hd,hpt⟩ z ⟨t,ht,ys z hz⟩ hdraw
    exact ⟨w,hwused, hw ▸ hpt, by simpa [p,hw] using hdraw⟩
  have qi : Injective (evalM (fun w ↦ (q w).1) (C := C)) := by
    intro x x' hh
    apply u.injective
    apply Subtype.ext
    exact (evalQ_eq q u he x).symm.trans (hh.trans (evalQ_eq q u he x'))
  obtain ⟨coord,hcoord⟩ := exists_segment_coordinate (k i) (k j)
  have bary : (∑ w, x.1 w • p w) = ∑ z, y.1 z • r z := (nested_eval k q _ _ (he x)).symm.trans xy
  have coordMean : ∑ w, x.1 w * (p w) coord = ∑ z, y.1 z * (r z) coord := by
    have h := congrArg (fun pt : E ↦ pt coord) bary
    simpa only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using h
  have samepos := CommonLineMesh.same_support_positions x.1 y.1 (fun w ↦ p w coord) (fun z ↦ r z coord)
    x.2.1.1 x.2.1.2 y.2.1.1 y.2.1.2 coordMean
  have gapX (l m : U) (z : Z) (hl : 0 < x.1 l) (hm : 0 < x.1 m) (hz : 0 < y.1 z) :
      r z coord ∉ Ioo (p l coord) (p m coord) := by
    intro h
    obtain ⟨α,ha,hb,hpos⟩ := segment_interpolate hcoord (xp l hl) (xp m hm) (yp z hz) h.1 h.2
    obtain ⟨w,hw,hwOn,hwpos⟩ := pre z hz
    have mon {v : U} (hv : 0 < x.1 v) : On t₀ (q v) :=
      fun j hj ↦ xo v hv j (fun h ↦ hj (hdt h))
    let new := mix ht₀ (q l) (q m) (mon hl) (mon hm) α ha.le hb.le
    have hn : On {i,j} new := mix_in ht₀ _ _ _ _ (xo l hl) (xo m hm) _ _ _
    have hnpos : g k new = (1-α) • p l + α • p m := mix_draw ht₀ k .. 
    have hh : q w = new := unique ⟨_,hd,hwOn⟩ ⟨_,hd,hn⟩ (hwpos.trans (hpos.trans hnpos.symm))
    have hne : l ≠ m := fun eq ↦ (lt_irrefl _ (eq ▸ h.1.trans h.2))
    exact no_vertex_inside_edge (fun v ↦ (q v).1) qi hs (xs l hl) (xs m hm) hne hw ha hb
      (congrArg Subtype.val hh)
  have gapY (z z' : Z) (w : U) (hz : 0 < y.1 z) (hz' : 0 < y.1 z') (hw : 0 < x.1 w) :
      p w coord ∉ Ioo (r z coord) (r z' coord) := by
    intro h
    obtain ⟨α,ha,hb,hpos⟩ := segment_interpolate hcoord (yp z hz) (yp z' hz') (xp w hw) h.1 h.2
    obtain ⟨zz,hh,hlabel⟩ := total w ⟨_,hd,xo w hw⟩
    have heq := ((nodes w zz).mp hlabel).2
    have hne : z ≠ z' := fun eq ↦ (lt_irrefl _ (eq ▸ h.1.trans h.2))
    exact no_vertex_inside_edge r hinj ht (ys z hz) (ys z' hz') hne hh ha hb (heq.symm.trans hpos)
  have hpairs := samepos gapX gapY
  have hmatch (z) (hz : y.1 z ≠ 0) : ∃ w ∈ s, a w = b z := by
    have hz' := lt_of_le_of_ne (y.2.1.1 z) (Ne.symm hz)
    obtain ⟨w,hw,hpos⟩ := hpairs z hz'
    exact ⟨w,xs w hw,(nodes w z).mpr ⟨⟨_,hd,xo w hw⟩,hcoord (xp w hw) (yp z hz') hpos⟩⟩
  obtain ⟨x',hxy⟩ := lift_coords a b s hs y hmatch
  obtain ⟨hx',heq⟩ := forward F P k r L C q u a b he full nodes x' y hxy
  have eq : x' = x := u.injective (unique hx' ⟨_,hd,hxd⟩ (heq.trans xy.symm))
  exact eq ▸ hxy

end Matching2D

theorem CombinedFanProof2 : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H2 := by
  intro V Z U W vf zf uf wd F P k r L C q u a b hp uniq rInj _ he full nodes total hits lines x y
  constructor
  · exact Matching2D.forward F P k r L C q u a b he full nodes x y
  · rintro ⟨hx,hp'⟩
    exact Matching2D.backward F P k r L C q u a b hp uniq rInj he full nodes total hits lines x y hx hp'

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
theorem planeComplex_baryEval_coordZero_exposed
    (K : PlaneComplex) {t : Finset K.Vertex} (ht : t ∈ K.cells)
    (hnonneg : ∀ v ∈ t, 0 ≤ K.position v 0) :
    ∃ b : Finset K.Vertex,
      b ⊆ t ∧ b.card ≤ 2 ∧
        ∀ x : GeometricRealization K.Vertex K.cells,
          (∀ v ∉ t, x.1 v = 0) →
            (K.baryEval x.1 0 = 0 ↔ ∀ v ∉ b, x.1 v = 0) := by
  classical
  let b := t.filter fun v ↦ K.position v 0 = 0
  have hbt : b ⊆ t := Finset.filter_subset _ _
  have hbcard : b.card ≤ 2 := by
    by_contra hcard
    have htcard : t.card = 3 := K.card_of_mem_cells ht
    have hble : b.card ≤ t.card := Finset.card_le_card hbt
    have hbcard3 : b.card = 3 := by omega
    have hbeq : b = t :=
      Finset.eq_of_subset_of_card_le hbt (by omega)
    let H : AffineSubspace ℝ Plane :=
      (LinearMap.ker
        (PiLp.projₗ 2 (fun _ : Fin 2 ↦ ℝ) 0)).toAffineSubspace
    have hspanTop :
        affineSpan ℝ (Set.range fun v : t ↦ K.position v) = ⊤ :=
      ((K.affineIndependent t (K.mem_simplexes_of_mem_cells ht))
        |>.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by
          simpa [Plane] using htcard)
    have hspanH :
        affineSpan ℝ (Set.range fun v : t ↦ K.position v) ≤ H := by
      apply affineSpan_le.mpr
      rintro p ⟨v, rfl⟩
      change K.position v.1 0 = 0
      have hvb : v.1 ∈ b := by rw [hbeq]; exact v.2
      exact (Finset.mem_filter.mp hvb).2
    have htopH : (⊤ : AffineSubspace ℝ Plane) ≤ H := by
      rw [← hspanTop]
      exact hspanH
    let p : Plane := EuclideanSpace.single 0 1
    have hpTop : p ∈ (⊤ : AffineSubspace ℝ Plane) := by simp
    have hpH := htopH hpTop
    change p 0 = 0 at hpH
    simp [p] at hpH
  refine ⟨b, hbt, hbcard, ?_⟩
  intro x hxt
  rw [K.baryEval_eq_sum_of_support hxt]
  have hcoord :
      (∑ v ∈ t, x.1 v • K.position v : Plane) 0 =
        ∑ v ∈ t, x.1 v * K.position v 0 := by
    change
      ((PiLp.projₗ 2 (fun _ : Fin 2 ↦ ℝ) 0) : Plane →ₗ[ℝ] ℝ)
          (∑ v ∈ t, x.1 v • K.position v) =
        ∑ v ∈ t, x.1 v * K.position v 0
    simp
  rw [hcoord]
  constructor
  · intro hsum
    have hterms : ∀ v ∈ t, x.1 v * K.position v 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun v hv ↦ mul_nonneg (x.2.1.1 v) (hnonneg v hv))).mp hsum
    intro v hvb
    by_cases hvt : v ∈ t
    · have hvpos : K.position v 0 ≠ 0 := by
        intro hvzero
        exact hvb (Finset.mem_filter.mpr ⟨hvt, hvzero⟩)
      exact (mul_eq_zero.mp (hterms v hvt)).resolve_right hvpos
    · exact hxt v hvt
  · intro hx
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hvb : v ∈ b
    · rw [(Finset.mem_filter.mp hvb).2, mul_zero]
    · rw [hx v hvb, zero_mul]

end LeanEval.Topology.ClassificationOfSurfaces.Moise

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open Set Function

theorem CombinedFanProof3 : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H3 := by
  intro V Z zf zd k r L hr hc ha hi half lines
  let M : TriangleMesh := {
    Vertex := Z, position := r, position_injective := hr, triangles := L,
    card_triangle := hc, affineIndependent_triangle := ha, triangle_inter := hi }
  let K := M.toPlaneComplex
  have hfaces : K.cells = L := M.toPlaneComplex_cells
  have hd : GeometricRealization Z L = GeometricRealization K.Vertex K.cells :=
    congrArg (GeometricRealization Z) hfaces.symm
  let H := (Homeomorph.setCongr hd).trans ((K.realizationHomeomorph M.toPlaneComplex_isPure2).trans
    (Homeomorph.setCongr M.toPlaneComplex_support))
  refine ⟨H, fun _ ↦ rfl, ?_, ?_⟩
  · intro t ht
    have hnn (z) (hz : z ∈ t) : 0 ≤ r z 0 := by
      apply half
      exact Set.mem_iUnion₂.mpr ⟨t,ht,subset_convexHull ℝ _ ⟨z,hz,rfl⟩⟩
    obtain ⟨b,hbt,hbc,hb⟩ := planeComplex_baryEval_coordZero_exposed K (hfaces ▸ ht) hnn
    refine ⟨b,hbt,hbc,?_⟩
    intro x hxt
    exact hb ((Homeomorph.setCongr hd) x) hxt
  · intro i j y hy z hz
    obtain ⟨t,ht,s,hst,-,-,hcell,hseg⟩ :=
      lines i j (H y).1 hy (H y).2
    obtain ⟨weights,hsupp,h0,h1,he⟩ := K.exists_weights_of_mem_cellCarrier (t := s) hcell
    let y' : GeometricRealization Z L := ⟨weights,⟨h0,h1⟩,t,ht,fun v hv ↦ hsupp v (fun h ↦ hv (hst h))⟩
    have hy' : y' = y := H.injective (Subtype.ext he)
    apply hseg
    by_contra hn
    exact hz (hy' ▸ hsupp z hn)


/-! Relabeling barycentric coordinates along an injection. -/
open Set Function

namespace ExteriorReindex
abbrev X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}

noncomputable def push {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) (w : W) :=
  ∑ i, if e i = w then x i else 0

theorem push_at {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) (v : V) :
    push e x (e v) = x v := by
  classical
  simp [push, e.injective.eq_iff]

theorem push_off {V W : Type} [Fintype V] [DecidableEq W] (e : V ↪ W) (x : V → ℝ)
    {s : Finset V} (h : ∀ i ∉ s, x i = 0) {w : W} (hw : w ∉ s.map e) : push e x w = 0 := by
  unfold push
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : e v = w
  · exact if_pos hv ▸ h v (fun h' ↦ hw (Finset.mem_map.mpr ⟨v,h',hv⟩))
  · exact if_neg hv

theorem push_sum {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] (e : V ↪ W) (x : V → ℝ) :
    ∑ w, push e x w = ∑ i, x i := by
  unfold push
  rw [Finset.sum_comm]
  simp

theorem mainReindex : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H4 := by
  intro V W vf wf vd wd e F
  classical
  let T := F.image (fun t ↦ t.map e)
  have retract (x : X W T) : push e (fun v ↦ x.1 (e v)) = x.1 := by
    funext w
    by_cases hw : ∃ v, e v = w
    · obtain ⟨v,rfl⟩ := hw
      exact push_at e _ v
    · obtain ⟨t,ht,hx⟩ := x.2.2
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
      have h0 := hx w (fun h ↦ let ⟨v,_,he⟩ := Finset.mem_map.mp h; hw ⟨v,he⟩)
      rw [h0]
      unfold push
      exact Finset.sum_eq_zero fun v _ ↦ if_neg (fun h ↦ hw ⟨v,h⟩)
  let restrict (x : X W T) : X V F := by
    refine ⟨fun v ↦ x.1 (e v), ?_⟩
    obtain ⟨t,ht,hx⟩ := x.2.2
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨⟨fun v ↦ x.2.1.1 _, ?_⟩, s, hs, ?_⟩
    · rw [← push_sum e, retract]
      exact x.2.1.2
    · intro v hv
      apply hx
      simpa using hv
  let extend (x : X V F) : X W T := by
    refine ⟨push e x.1, ?_⟩
    obtain ⟨s,hs,hx⟩ := x.2.2
    refine ⟨⟨?_, by rw [push_sum]; exact x.2.1.2⟩,s.map e,Finset.mem_image.mpr ⟨s,hs,rfl⟩,?_⟩
    · intro w
      apply Finset.sum_nonneg
      intro v _
      split <;> first | exact x.2.1.1 v | exact le_rfl
    · exact fun w hw ↦ push_off e x.1 hx hw
  let H : X W T ≃ₜ X V F := {
    toFun := restrict, invFun := extend
    left_inv := fun x ↦ Subtype.ext (retract x)
    right_inv := fun x ↦ Subtype.ext (funext fun v ↦ push_at e x.1 v)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_pi fun v ↦ (continuous_apply (e v)).comp continuous_subtype_val
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro w
      apply continuous_finsetSum
      intro v _
      change Continuous (fun x : X V F ↦ if e v = w then x.1 v else 0)
      by_cases h : e v = w
      · simp only [if_pos h]
        exact (continuous_apply v).comp continuous_subtype_val
      · simp only [if_neg h]
        exact continuous_const }
  refine ⟨H, fun x ↦ (retract x).symm, ?_⟩
  intro B hB t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨d, hd, hc, hb⟩ := hB s hs
  refine ⟨d.map e, Finset.map_subset_map.mpr hd, by simpa using hc, ?_⟩
  intro x hx
  have hx' : ∀ v ∉ s, (H x).1 v = 0 := fun v hv ↦ hx (e v) (by simpa using hv)
  rw [Set.mem_preimage, hb (H x) hx']
  constructor
  · intro h w hw
    exact ((congrFun (retract x) w).symm.trans (push_off e _ h hw))
  · intro h v hv
    exact h (e v) (by simpa using hv)

end ExteriorReindex
theorem CombinedFanProof4 : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.H4 := ExteriorReindex.mainReindex

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H2 := OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2_R1.main CombinedFanProof1 CombinedFanProof2 CombinedFanProof3 CombinedFanProof4
