import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. Released under the Apache 2.0 license.
Planar subdivisions, adapted from e3c7230fe78d7b056a415d9ecae6f77887046b32, with Lean 4.33.1 port 4c9d504048c086f16f17b84259821539b90672fb.
-/


section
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
noncomputable abbrev reindex {V' : Type} [Fintype V'] [DecidableEq V']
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
noncomputable def toPlaneComplex : PlaneComplex where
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
noncomputable def oneSkeleton : PlaneComplex where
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
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
noncomputable def affineBasisOfTriangle (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) :
    AffineBasis (Fin 3) ℝ Plane where
  toFun := p
  ind' := hp
  tot' := (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
    simp [Plane])
noncomputable def triangleAffineEquiv (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) : Plane ≃ᵃ[ℝ] Plane :=
  let bp := affineBasisOfTriangle p hp
  let bq := affineBasisOfTriangle q hq
  AffineEquiv.ofLinearEquiv
    ((bp.basisOf 0).equiv (bq.basisOf 0) (Equiv.refl _)) (p 0) (q 0)
@[simp] theorem triangleAffineEquiv_apply (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) (i : Fin 3) :
    triangleAffineEquiv p q hp hq (p i) = q i := by
  fin_cases i
  · simp [triangleAffineEquiv]
  · change ((affineBasisOfTriangle p hp).basisOf 0).equiv
        ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
          (p 1 - p 0) + q 0 = q 1
    let j : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
    have hpvec : p 1 - p 0 =
        (affineBasisOfTriangle p hp).basisOf 0 j := by
      have h := (affineBasisOfTriangle p hp).basisOf_apply 0 j
      change (affineBasisOfTriangle p hp).basisOf 0 j = p 1 - p 0 at h
      exact h.symm
    have hqvec : (affineBasisOfTriangle q hq).basisOf 0 j =
        q 1 - q 0 := by
      have h := (affineBasisOfTriangle q hq).basisOf_apply 0 j
      change (affineBasisOfTriangle q hq).basisOf 0 j = q 1 - q 0 at h
      exact h
    have hequiv := ((affineBasisOfTriangle p hp).basisOf 0).equiv_apply
      j ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
    rw [hpvec]
    rw [hequiv]
    simp only [Equiv.refl_apply]
    rw [hqvec]
    abel
  · change ((affineBasisOfTriangle p hp).basisOf 0).equiv
        ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
          (p 2 - p 0) + q 0 = q 2
    let j : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
    have hpvec : p 2 - p 0 =
        (affineBasisOfTriangle p hp).basisOf 0 j := by
      have h := (affineBasisOfTriangle p hp).basisOf_apply 0 j
      change (affineBasisOfTriangle p hp).basisOf 0 j = p 2 - p 0 at h
      exact h.symm
    have hqvec : (affineBasisOfTriangle q hq).basisOf 0 j =
        q 2 - q 0 := by
      have h := (affineBasisOfTriangle q hq).basisOf_apply 0 j
      change (affineBasisOfTriangle q hq).basisOf 0 j = q 2 - q 0 at h
      exact h
    have hequiv := ((affineBasisOfTriangle p hp).basisOf 0).equiv_apply
      j ((affineBasisOfTriangle q hq).basisOf 0) (Equiv.refl _)
    rw [hpvec]
    rw [hequiv]
    simp only [Equiv.refl_apply]
    rw [hqvec]
    abel
theorem triangleAffineEquiv_image_convexHull (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q) :
    triangleAffineEquiv p q hp hq '' convexHull ℝ (Set.range p) =
      convexHull ℝ (Set.range q) := by
  change (triangleAffineEquiv p q hp hq).toAffineMap '' convexHull ℝ (Set.range p) = _
  rw [(triangleAffineEquiv p q hp hq).toAffineMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (triangleAffineEquiv_apply p q hp hq i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, triangleAffineEquiv_apply p q hp hq i⟩
theorem triangleAffineEquiv_apply_lineMap (p q : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q)
    (i j : Fin 3) (c : ℝ) :
    triangleAffineEquiv p q hp hq (AffineMap.lineMap (p i) (p j) c) =
      AffineMap.lineMap (q i) (q j) c := by
  let e := triangleAffineEquiv p q hp hq
  have h := AffineMap.apply_lineMap e.toAffineMap (p i) (p j) c
  change e (AffineMap.lineMap (p i) (p j) c) =
    AffineMap.lineMap (e (p i)) (e (p j)) c at h
  rw [h, triangleAffineEquiv_apply, triangleAffineEquiv_apply]
theorem affineIndependent_plane_triple_of_det_ne_zero {p₀ p₁ p₂ : Plane}
    (hdet : (p₁ - p₀) 0 * (p₂ - p₀) 1 - (p₁ - p₀) 1 * (p₂ - p₀) 0 ≠ 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert p₀ {p₁, p₂})).mp hcol
  obtain ⟨a, ha⟩ := hv p₁ (by simp)
  obtain ⟨b, hb⟩ := hv p₂ (by simp)
  have ha0 := congrArg (fun x : Plane => x 0) ha
  have ha1 := congrArg (fun x : Plane => x 1) ha
  have hb0 := congrArg (fun x : Plane => x 0) hb
  have hb1 := congrArg (fun x : Plane => x 1) hb
  apply hdet
  simp only [PiLp.sub_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at ha0 ha1 hb0 hb1 ⊢
  rw [ha0, ha1, hb0, hb1]
  ring
theorem convexHull_inter_affine_zero_of_nonneg (s : Finset Plane) (f : Plane →ᵃ[ℝ] ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    convexHull ℝ (s : Set Plane) ∩ {x | f x = 0} =
      convexHull ℝ ((s.filter fun x => f x = 0 : Finset Plane) : Set Plane) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hxconv, hxzero⟩
    obtain ⟨w, hw0, hw1, hwcenter⟩ := Finset.mem_convexHull.mp hxconv
    have hsumf : ∑ y ∈ s, w y * f y = 0 := by
      calc
        ∑ y ∈ s, w y * f y = s.affineCombination ℝ f w := by
          simpa only [smul_eq_mul] using
            (Finset.affineCombination_eq_linear_combination s f w hw1).symm
        _ = f (s.affineCombination ℝ id w) :=
          (s.map_affineCombination id w hw1 f).symm
        _ = f (s.centerMass w id) := by
          congr 1
          rw [Finset.affineCombination_eq_linear_combination s id w hw1,
            Finset.centerMass_eq_of_sum_1 s id hw1]
        _ = f x := by rw [hwcenter]
        _ = 0 := hxzero
    have hterm0 : ∀ y ∈ s, w y * f y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hw0 y hy) (hf y hy)).mp hsumf
    have hwzero : ∀ y ∈ s, f y ≠ 0 → w y = 0 := by
      intro y hy hfy
      exact (mul_eq_zero.mp (hterm0 y hy)).resolve_right hfy
    let z := s.filter fun y => f y = 0
    have hzsub : z ⊆ s := Finset.filter_subset _ _
    have hsumz : ∑ y ∈ z, w y = 1 := by
      calc
        ∑ y ∈ z, w y = ∑ y ∈ s, w y := Finset.sum_subset hzsub fun y hy hynot =>
          hwzero y hy (by
            intro hfy
            apply hynot
            simp only [z, Finset.mem_filter, hy, hfy, and_self])
        _ = 1 := hw1
    apply Finset.mem_convexHull.mpr
    refine ⟨w, fun y hy => hw0 y (hzsub hy), hsumz, ?_⟩
    have hcenter : z.centerMass w id = s.centerMass w id := by
      rw [Finset.centerMass_eq_of_sum_1 z id hsumz,
        Finset.centerMass_eq_of_sum_1 s id hw1]
      exact Finset.sum_subset hzsub fun y hy hynot => by
        rw [hwzero y hy (by
          intro hfy
          apply hynot
          simp only [z, Finset.mem_filter, hy, hfy, and_self]), zero_smul]
    exact hcenter.trans hwcenter
  · apply convexHull_min
    · intro x hx
      have hx' := subset_convexHull ℝ (s : Set Plane)
        (show x ∈ s from (Finset.mem_filter.mp hx).1)
      exact ⟨hx', (Finset.mem_filter.mp hx).2⟩
    · exact (convex_convexHull ℝ (s : Set Plane)).inter
        ((convex_singleton (0 : ℝ)).affine_preimage f)
theorem convexHull_inter_affine_zero_of_nonneg_set (s : Set Plane)
    (f : Plane →ᵃ[ℝ] ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    convexHull ℝ s ∩ {x | f x = 0} =
      convexHull ℝ (s ∩ {x | f x = 0}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hxHull, hxZero⟩
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hwz⟩ :=
      (mem_convexHull_iff_exists_fintype.mp hxHull)
    let t : Finset Plane := Finset.univ.image z
    have hxt : x ∈ convexHull ℝ (t : Set Plane) := by
      exact mem_convexHull_of_exists_fintype w z hw0 hw1
        (fun i => Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        (by simp only [hwz])
    have htNonneg : ∀ y ∈ t, 0 ≤ f y := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact hf (z i) (hz i)
    have hxFace :
        x ∈ convexHull ℝ ((t.filter fun y => f y = 0 : Finset Plane) : Set Plane) := by
      rw [← convexHull_inter_affine_zero_of_nonneg t f htNonneg]
      exact ⟨hxt, hxZero⟩
    apply convexHull_mono ?_ hxFace
    intro y hy
    have hyt := Finset.mem_filter.mp hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyt.1
    exact ⟨hz i, hyt.2⟩
  · apply convexHull_min
    · intro x hx
      exact ⟨subset_convexHull ℝ s hx.1, hx.2⟩
    · exact (convex_convexHull ℝ s).inter
        ((convex_singleton (0 : ℝ)).affine_preimage f)
theorem convexHull_inter_of_affine_separation (s t u : Finset Plane)
    (f : Plane →ᵃ[ℝ] ℝ) (hs : ∀ x ∈ s, 0 ≤ f x) (ht : ∀ x ∈ t, f x ≤ 0)
    (hszero : s.filter (fun x => f x = 0) = u)
    (htzero : t.filter (fun x => f x = 0) = u) :
    convexHull ℝ (s : Set Plane) ∩ convexHull ℝ (t : Set Plane) =
      convexHull ℝ (u : Set Plane) := by
  let g : Plane →ᵃ[ℝ] ℝ := -f
  have hg : ∀ x ∈ t, 0 ≤ g x := by
    intro x hx
    change 0 ≤ -f x
    linarith [ht x hx]
  have hgzero : t.filter (fun x => g x = 0) = u := by
    rw [← htzero]
    apply Finset.filter_congr
    intro x hx
    simp [g]
  have hsface := convexHull_inter_affine_zero_of_nonneg s f hs
  rw [hszero] at hsface
  have htface := convexHull_inter_affine_zero_of_nonneg t g hg
  rw [hgzero] at htface
  apply Set.Subset.antisymm
  · intro x hx
    have hsnonneg : 0 ≤ f x := by
      apply convexHull_min (fun y hy => hs y hy)
        ((convex_Ici (0 : ℝ)).affine_preimage f) hx.1
    have htnonpos : f x ≤ 0 := by
      apply convexHull_min (fun y hy => ht y hy)
        ((convex_Iic (0 : ℝ)).affine_preimage f) hx.2
    have hxzero : f x = 0 := le_antisymm htnonpos hsnonneg
    rw [← hsface]
    exact ⟨hx.1, hxzero⟩
  · intro x hx
    have hxs : x ∈ convexHull ℝ (s : Set Plane) := by
      rw [← hsface] at hx
      exact hx.1
    have hxt : x ∈ convexHull ℝ (t : Set Plane) := by
      rw [← htface] at hx
      exact hx.1
    exact ⟨hxs, hxt⟩
theorem convexHull_image_inter_of_affine_separation {V : Type*} [DecidableEq V]
    (position : V → Plane) (_ : Function.Injective position) (s t : Finset V)
    (f : Plane →ᵃ[ℝ] ℝ) (hs : ∀ v ∈ s, 0 ≤ f (position v))
    (ht : ∀ v ∈ t, f (position v) ≤ 0)
    (hszero : ∀ v ∈ s, f (position v) = 0 ↔ v ∈ (s ∩ t))
    (htzero : ∀ v ∈ t, f (position v) = 0 ↔ v ∈ (s ∩ t)) :
    convexHull ℝ (position '' (s : Set V)) ∩ convexHull ℝ (position '' (t : Set V)) =
      convexHull ℝ (position '' ((s ∩ t : Finset V) : Set V)) := by
  classical
  have hsfilter : (s.image position).filter (fun x => f x = 0) =
      (s ∩ t).image position := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hvzero⟩
      exact ⟨v, (hszero v hv).mp hvzero, rfl⟩
    · rintro ⟨v, hvst, rfl⟩
      exact ⟨⟨v, (Finset.mem_inter.mp hvst).1, rfl⟩,
        (hszero v (Finset.mem_inter.mp hvst).1).mpr hvst⟩
  have htfilter : (t.image position).filter (fun x => f x = 0) =
      (s ∩ t).image position := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hvzero⟩
      exact ⟨v, (htzero v hv).mp hvzero, rfl⟩
    · rintro ⟨v, hvst, rfl⟩
      exact ⟨⟨v, (Finset.mem_inter.mp hvst).2, rfl⟩,
        (htzero v (Finset.mem_inter.mp hvst).2).mpr hvst⟩
  simpa only [Finset.coe_image] using
    convexHull_inter_of_affine_separation (s.image position) (t.image position)
      ((s ∩ t).image position) f
      (by rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact hs v hv)
      (by rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact ht v hv)
      hsfilter htfilter
def planePoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]
@[simp] theorem planePoint_apply_zero (x y : ℝ) : planePoint x y 0 = x := rfl
@[simp] theorem planePoint_apply_one (x y : ℝ) : planePoint x y 1 = y := rfl
def referenceSplitPosition (a b : ℝ) : Fin 5 → Plane :=
  ![planePoint 0 0, planePoint 1 0, planePoint 0 1, planePoint a 0, planePoint 0 b]
def referenceSplitTriangles : Finset (Finset (Fin 5)) :=
  {{0, 3, 4}, {1, 2, 3}, {2, 3, 4}}
theorem referenceSplitPosition_injective {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : Function.Injective (referenceSplitPosition a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp [referenceSplitPosition] at hij
    have h0 := congrArg (fun x : Plane => x 0) hij
    have h1 := congrArg (fun x : Plane => x 1) hij
    simp only [planePoint_apply_zero] at h0
    simp only [planePoint_apply_one] at h1
    linarith
theorem referenceSplit_triangle0_affineIndependent {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) :
    AffineIndependent ℝ ![planePoint 0 0, planePoint a 0, planePoint 0 b] := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
  nlinarith
theorem referenceSplit_triangle1_affineIndependent {a : ℝ} (ha1 : a < 1) :
    AffineIndependent ℝ ![planePoint a 0, planePoint 1 0, planePoint 0 1] := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
  nlinarith
theorem referenceSplit_triangle2_affineIndependent {a b : ℝ} (ha0 : 0 < a)
    (hb1 : b < 1) :
    AffineIndependent ℝ ![planePoint a 0, planePoint 0 1, planePoint 0 b] := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
  nlinarith
noncomputable def cartesianX : Plane →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toAffineMap
noncomputable def cartesianY : Plane →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toAffineMap
@[simp] theorem cartesianX_apply (p : Plane) : cartesianX p = p 0 := rfl
@[simp] theorem cartesianY_apply (p : Plane) : cartesianY p = p 1 := rfl
noncomputable def referenceOuterAffine (a b : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  a⁻¹ • cartesianX + b⁻¹ • cartesianY - AffineMap.const ℝ Plane 1
noncomputable def referenceDiagonalAffine (a : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  cartesianX + a • cartesianY - AffineMap.const ℝ Plane a
noncomputable def referenceVertexAffine (a b : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  cartesianX + (a * (1 + b) / (2 * b)) • cartesianY - AffineMap.const ℝ Plane a
@[simp] theorem referenceOuterAffine_planePoint (a b x y : ℝ) :
    referenceOuterAffine a b (planePoint x y) = a⁻¹ * x + b⁻¹ * y - 1 := rfl
@[simp] theorem referenceDiagonalAffine_planePoint (a x y : ℝ) :
    referenceDiagonalAffine a (planePoint x y) = x + a * y - a := rfl
@[simp] theorem referenceVertexAffine_planePoint (a b x y : ℝ) :
    referenceVertexAffine a b (planePoint x y) =
      x + (a * (1 + b) / (2 * b)) * y - a := rfl
private theorem affineIndependent_referenceTriangle0 {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) :
    AffineIndependent ℝ fun v : ({0, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v := by
  let e := (Fin.orderIsoTriple (0 : Fin 5) 3 4 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have heq : ((fun v : ({0, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v) ∘ e) =
      ![planePoint 0 0, planePoint a 0, planePoint 0 b] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact referenceSplit_triangle0_affineIndependent ha0 hb0
private theorem affineIndependent_referenceTriangle1 {a b : ℝ} (ha1 : a < 1) :
    AffineIndependent ℝ fun v : ({1, 2, 3} : Finset (Fin 5)) =>
      referenceSplitPosition a b v := by
  let e := (Fin.orderIsoTriple (1 : Fin 5) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 1 0, planePoint 0 1, planePoint a 0] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({1, 2, 3} : Finset (Fin 5)) =>
      referenceSplitPosition a b v) ∘ e) =
      ![planePoint 1 0, planePoint 0 1, planePoint a 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
private theorem affineIndependent_referenceTriangle2 {a b : ℝ} (ha0 : 0 < a)
    (hb1 : b < 1) :
    AffineIndependent ℝ fun v : ({2, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v := by
  let e := (Fin.orderIsoTriple (2 : Fin 5) 3 4 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 0 1, planePoint a 0, planePoint 0 b] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({2, 3, 4} : Finset (Fin 5)) =>
      referenceSplitPosition a b v) ∘ e) =
      ![planePoint 0 1, planePoint a 0, planePoint 0 b] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
noncomputable def referenceSplitMesh (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : TriangleMesh where
  Vertex := Fin 5
  position := referenceSplitPosition a b
  position_injective := referenceSplitPosition_injective ha0 ha1 hb0 hb1
  triangles := referenceSplitTriangles
  card_triangle := by
    intro t ht
    simp only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  affineIndependent_triangle := by
    intro t ht
    simp only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact affineIndependent_referenceTriangle0 ha0 hb0
    · exact affineIndependent_referenceTriangle1 ha1
    · exact affineIndependent_referenceTriangle2 ha0 hb1
  triangle_inter := by
    intro s hs t ht
    simp only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · simp
    · apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceVertexAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_zero, AffineMap.coe_neg,
            Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero, zero_sub, neg_neg,
            Matrix.cons_val, sub_self, neg_zero, Std.le_refl, zero_add, neg_sub, sub_nonneg] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, tsub_le_iff_right,
            zero_add, Matrix.cons_val, mul_one, sub_self, neg_zero, Std.le_refl] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, Fin.reduceEq,
            Finset.mem_singleton, or_self, or_false, referenceSplitPosition, Matrix.cons_val_zero,
            AffineMap.coe_neg, Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero,
            zero_sub, neg_neg, one_ne_zero, not_false_eq_true, Finset.inter_insert_of_notMem,
            or_true, Finset.inter_singleton_of_mem, iff_false, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val, sub_self, neg_zero, zero_add, neg_sub] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, zero_ne_one, Fin.reduceEq,
            Finset.mem_singleton, or_self, Fin.mk_one, or_false, referenceSplitPosition,
            Matrix.cons_val_one, Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, one_ne_zero,
            not_false_eq_true, Finset.inter_insert_of_notMem, or_true,
            Finset.inter_singleton_of_mem, iff_false, Fin.reduceFinMk, Matrix.cons_val, mul_one,
            zero_add, sub_self, neg_zero] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
    · apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceOuterAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceOuterAffine_planePoint, ha0.ne', hb0.ne']
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val, AffineMap.coe_neg,
            Pi.neg_apply, referenceOuterAffine_planePoint, mul_zero, mul_one, zero_add, neg_sub,
            tsub_le_iff_right, ne_eq, ha0.ne', not_false_eq_true, inv_mul_cancel₀, add_zero,
            sub_self, neg_zero, Std.le_refl, hb0.ne'];
          (try field_simp); nlinarith
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢; field_simp; nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceVertexAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_zero, AffineMap.coe_neg,
            Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero, zero_sub, neg_neg,
            Matrix.cons_val, sub_self, neg_zero, Std.le_refl, zero_add, neg_sub, sub_nonneg] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [referenceSplitPosition, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, tsub_le_iff_right,
            zero_add, Matrix.cons_val, mul_one, sub_self, neg_zero, Std.le_refl] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, Fin.reduceEq,
            Finset.mem_singleton, or_self, or_false, referenceSplitPosition, Matrix.cons_val_zero,
            AffineMap.coe_neg, Pi.neg_apply, referenceVertexAffine_planePoint, mul_zero, add_zero,
            zero_sub, neg_neg, one_ne_zero, not_false_eq_true, Finset.inter_insert_of_notMem,
            or_true, Finset.inter_singleton_of_mem, iff_false, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val, sub_self, neg_zero, zero_add, neg_sub] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, zero_ne_one, Fin.reduceEq,
            Finset.mem_singleton, or_self, Fin.mk_one, or_false, referenceSplitPosition,
            Matrix.cons_val_one, Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            referenceVertexAffine_planePoint, mul_zero, add_zero, neg_sub, one_ne_zero,
            not_false_eq_true, Finset.inter_insert_of_notMem, or_true,
            Finset.inter_singleton_of_mem, iff_false, Fin.reduceFinMk, Matrix.cons_val, mul_one,
            zero_add, sub_self, neg_zero] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
    · simp
    · apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (referenceDiagonalAffine a)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (-referenceOuterAffine a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceOuterAffine_planePoint, ha0.ne', hb0.ne']
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceOuterAffine_planePoint, ha0.ne', hb0.ne'];
          field_simp; nlinarith
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢
      · intro x hx
        fin_cases x <;> simp [referenceSplitPosition, referenceOuterAffine_planePoint,
          ha0.ne', hb0.ne'] at hx ⊢; field_simp; nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceSplitPosition_injective ha0 ha1 hb0 hb1) _ _ (referenceDiagonalAffine a)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · simp
theorem mem_convexHull_range_fin3_of_weights (p : Fin 3 → Plane) (x : Plane)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : w 0 + w 1 + w 2 = 1)
    (hx : w 0 • p 0 + w 1 • p 1 + w 2 • p 2 = x) :
    x ∈ convexHull ℝ (Set.range p) := by
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun i _ => hw i, ?_, ?_⟩
  · simpa [Fin.sum_univ_succ, add_assoc] using hsum
  · rw [Finset.affineCombination_eq_linear_combination]
    · simpa [Fin.sum_univ_succ, add_assoc] using hx
    · simpa [Fin.sum_univ_succ, add_assoc] using hsum
theorem mem_standardTriangle_iff (x : Plane) :
    x ∈ convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage cartesianX) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp
    · apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage cartesianY) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp
    · let f : Plane →ᵃ[ℝ] ℝ := cartesianX + cartesianY
      apply convexHull_min _ ((convex_Iic (1 : ℝ)).affine_preimage f) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp [f]
  · rintro ⟨hx0, hx1, hxsum⟩
    apply mem_convexHull_range_fin3_of_weights _ x
      ![1 - x 0 - x 1, x 0, x 1]
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp
      ring
    · ext i
      fin_cases i <;> simp [planePoint]
private theorem referenceTriangle0_carrier (a b : ℝ) :
    referenceSplitPosition a b '' (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![planePoint 0 0, planePoint a 0, planePoint 0 b] := by
  ext x
  simp [referenceSplitPosition]
  tauto
private theorem referenceTriangle1_carrier (a b : ℝ) :
    referenceSplitPosition a b '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![planePoint 1 0, planePoint 0 1, planePoint a 0] := by
  ext x
  simp [referenceSplitPosition]
  tauto
private theorem referenceTriangle2_carrier (a b : ℝ) :
    referenceSplitPosition a b '' (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![planePoint 0 1, planePoint a 0, planePoint 0 b] := by
  ext x
  simp [referenceSplitPosition]
  tauto
theorem referenceSplit_union (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (⋃ t ∈ referenceSplitTriangles,
      convexHull ℝ (referenceSplitPosition a b '' (t : Set (Fin 5)))) =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    have ht' : t = {0, 3, 4} ∨ t = {1, 2, 3} ∨ t = {2, 3, 4} := by
      simpa only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] using ht
    rcases ht' with rfl | rfl | rfl
    · rw [referenceTriangle0_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;>
        simp [ha0.le, ha1.le, hb0.le, hb1.le]
    · rw [referenceTriangle1_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;>
        simp [ha0.le, ha1.le]
    · rw [referenceTriangle2_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;>
        simp [ha0.le, ha1.le, hb0.le, hb1.le]
  · intro hx
    obtain ⟨hx0, hx1, hxsum⟩ := (mem_standardTriangle_iff x).mp hx
    by_cases houter : x 0 / a + x 1 / b ≤ 1
    · refine ⟨{0, 3, 4}, Finset.mem_insert_self _ _, ?_⟩
      rw [referenceTriangle0_carrier]
      apply mem_convexHull_range_fin3_of_weights _ x
        ![1 - x 0 / a - x 1 / b, x 0 / a, x 1 / b]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
          linarith
        · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact div_nonneg hx0 ha0.le
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg hx1 hb0.le
      · simp
        ring
      · ext i
        fin_cases i <;> simp [planePoint] <;> field_simp
    · have houter' : 1 ≤ x 0 / a + x 1 / b := le_of_not_ge houter
      by_cases hdiag : 0 ≤ x 0 + a * x 1 - a
      · have h1a : 1 - a ≠ 0 := by linarith
        refine ⟨{1, 2, 3}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        rw [referenceTriangle1_carrier]
        apply mem_convexHull_range_fin3_of_weights _ x
          ![(x 0 + a * x 1 - a) / (1 - a), x 1,
            (1 - x 0 - x 1) / (1 - a)]
        · intro i
          fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
            exact div_nonneg hdiag (by linarith)
          · simpa using hx1
          · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
            exact div_nonneg (by linarith) (by linarith)
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          field_simp [h1a]
          ring
        · ext i
          fin_cases i <;> simp [planePoint] ; field_simp [h1a] ; ring
      · have hdiag' : x 0 + a * x 1 - a ≤ 0 := le_of_not_ge hdiag
        have h1b : 1 - b ≠ 0 := by linarith
        have hnum0 : 0 ≤ x 1 - b + b * (x 0 / a) := by
          have hy : 1 - x 0 / a ≤ x 1 / b := by linarith
          have hy' : (1 - x 0 / a) * b ≤ x 1 := (le_div_iff₀ hb0).mp hy
          linarith
        have hnum2 : 0 ≤ 1 - x 1 - x 0 / a := by
          have hxdiv : x 0 / a ≤ 1 - x 1 :=
            (div_le_iff₀ ha0).mpr (by nlinarith [hdiag'])
          linarith
        refine ⟨{2, 3, 4}, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
        rw [referenceTriangle2_carrier]
        apply mem_convexHull_range_fin3_of_weights _ x
          ![(x 1 - b + b * (x 0 / a)) / (1 - b), x 0 / a,
            (1 - x 1 - x 0 / a) / (1 - b)]
        · intro i
          fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
            exact div_nonneg hnum0 (by linarith)
          · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact div_nonneg hx0 ha0.le
          · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
            exact div_nonneg hnum2 (by linarith)
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [h1b, ha0.ne']
          ring
        · ext i
          fin_cases i <;> simp [planePoint] <;>
            field_simp [h1b, ha0.ne']; ring
theorem referenceSplitMesh_support (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (referenceSplitMesh a b ha0 ha1 hb0 hb1).toPlaneComplex.support =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  rw [TriangleMesh.toPlaneComplex_support]
  change (⋃ t ∈ referenceSplitTriangles,
    convexHull ℝ (referenceSplitPosition a b '' (t : Set (Fin 5)))) = _
  exact referenceSplit_union a b ha0 ha1 hb0 hb1
def referenceEdgeSplitPosition (c : ℝ) : Fin 4 → Plane :=
  ![planePoint 0 0, planePoint 1 0, planePoint 0 1, planePoint c 0]
def referenceEdgeSplitTriangles : Finset (Finset (Fin 4)) :=
  {{0, 2, 3}, {1, 2, 3}}
theorem referenceEdgeSplitPosition_injective {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Function.Injective (referenceEdgeSplitPosition c) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp [referenceEdgeSplitPosition] at hij
    have h0 := congrArg (fun x : Plane => x 0) hij
    have h1 := congrArg (fun x : Plane => x 1) hij
    simp only [planePoint_apply_zero] at h0
    simp only [planePoint_apply_one] at h1
    linarith
private theorem affineIndependent_referenceEdgeTriangle0 {c : ℝ} (hc0 : 0 < c) :
    AffineIndependent ℝ fun v : ({0, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v := by
  let e := (Fin.orderIsoTriple (0 : Fin 4) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 0 0, planePoint 0 1, planePoint c 0] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({0, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v) ∘ e) =
      ![planePoint 0 0, planePoint 0 1, planePoint c 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
private theorem affineIndependent_referenceEdgeTriangle1 {c : ℝ} (hc1 : c < 1) :
    AffineIndependent ℝ fun v : ({1, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v := by
  let e := (Fin.orderIsoTriple (1 : Fin 4) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : AffineIndependent ℝ ![planePoint 1 0, planePoint 0 1, planePoint c 0] := by
    apply affineIndependent_plane_triple_of_det_ne_zero
    simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({1, 2, 3} : Finset (Fin 4)) =>
      referenceEdgeSplitPosition c v) ∘ e) =
      ![planePoint 1 0, planePoint 0 1, planePoint c 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
noncomputable def referenceEdgeSplitMesh (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    TriangleMesh where
  Vertex := Fin 4
  position := referenceEdgeSplitPosition c
  position_injective := referenceEdgeSplitPosition_injective hc0 hc1
  triangles := referenceEdgeSplitTriangles
  card_triangle := by
    intro t ht
    simp only [referenceEdgeSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  affineIndependent_triangle := by
    intro t ht
    simp only [referenceEdgeSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact affineIndependent_referenceEdgeTriangle0 hc0
    · exact affineIndependent_referenceEdgeTriangle1 hc1
  triangle_inter := by
    intro s hs t ht
    simp only [referenceEdgeSplitTriangles, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · simp
    · apply convexHull_image_inter_of_affine_separation _
        (referenceEdgeSplitPosition_injective hc0 hc1) _ _ (-referenceDiagonalAffine c)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · rw [Set.inter_comm]
      apply convexHull_image_inter_of_affine_separation _
        (referenceEdgeSplitPosition_injective hc0 hc1) _ _ (-referenceDiagonalAffine c)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [referenceEdgeSplitPosition, referenceDiagonalAffine_planePoint] at hx ⊢;
          nlinarith
    · simp
private theorem referenceEdgeTriangle0_carrier (c : ℝ) :
    referenceEdgeSplitPosition c '' (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) =
      Set.range ![planePoint 0 0, planePoint 0 1, planePoint c 0] := by
  ext x
  simp [referenceEdgeSplitPosition]
  tauto
private theorem referenceEdgeTriangle1_carrier (c : ℝ) :
    referenceEdgeSplitPosition c '' (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) =
      Set.range ![planePoint 1 0, planePoint 0 1, planePoint c 0] := by
  ext x
  simp [referenceEdgeSplitPosition]
  tauto
theorem referenceEdgeSplit_union (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (⋃ t ∈ referenceEdgeSplitTriangles,
      convexHull ℝ (referenceEdgeSplitPosition c '' (t : Set (Fin 4)))) =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    have ht' : t = {0, 2, 3} ∨ t = {1, 2, 3} := by
      simpa only [referenceEdgeSplitTriangles, Finset.mem_insert,
        Finset.mem_singleton, or_false] using ht
    rcases ht' with rfl | rfl
    · rw [referenceEdgeTriangle0_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;> simp [hc0.le, hc1.le]
    · rw [referenceEdgeTriangle1_carrier] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (mem_standardTriangle_iff _).mpr <;> simp [hc0.le, hc1.le]
  · intro hx
    obtain ⟨hx0, hx1, hxsum⟩ := (mem_standardTriangle_iff x).mp hx
    by_cases hd : x 0 + c * x 1 - c ≤ 0
    · refine ⟨{0, 2, 3}, Finset.mem_insert_self _ _, ?_⟩
      rw [referenceEdgeTriangle0_carrier]
      apply mem_convexHull_range_fin3_of_weights _ x
        ![1 - x 1 - x 0 / c, x 1, x 0 / c]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
          have hxdiv : x 0 / c ≤ 1 - x 1 :=
            (div_le_iff₀ hc0).mpr (by nlinarith [hd])
          have : x 0 / c + x 1 ≤ 1 := by linarith
          linarith
        · simpa using hx1
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg hx0 hc0.le
      · simp
        ring
      · ext i
        fin_cases i <;> simp [planePoint] ; field_simp [hc0.ne']
    · have hd' : 0 ≤ x 0 + c * x 1 - c := le_of_not_ge hd
      have h1c : 1 - c ≠ 0 := by linarith
      refine ⟨{1, 2, 3}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [referenceEdgeTriangle1_carrier]
      apply mem_convexHull_range_fin3_of_weights _ x
        ![(x 0 + c * x 1 - c) / (1 - c), x 1,
          (1 - x 0 - x 1) / (1 - c)]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
          exact div_nonneg hd' (by linarith)
        · simpa using hx1
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg (by linarith) (by linarith)
      · simp
        field_simp [h1c]
        ring
      · ext i
        fin_cases i <;> simp [planePoint] ; field_simp [h1c] ; ring
theorem referenceEdgeSplitMesh_support (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (referenceEdgeSplitMesh c hc0 hc1).toPlaneComplex.support =
      convexHull ℝ (Set.range ![planePoint 0 0, planePoint 1 0, planePoint 0 1]) := by
  rw [TriangleMesh.toPlaneComplex_support]
  change (⋃ t ∈ referenceEdgeSplitTriangles,
    convexHull ℝ (referenceEdgeSplitPosition c '' (t : Set (Fin 4)))) = _
  exact referenceEdgeSplit_union c hc0 hc1
noncomputable def affineCutPoint (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) : Plane :=
  AffineMap.lineMap p q (f p / (f p - f q))
namespace affineCutPoint
variable (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane)
theorem parameter_pos (hp : 0 < f p) (hq : f q < 0) :
    0 < f p / (f p - f q) := by
  exact div_pos hp (by linarith)
theorem parameter_lt_one (hp : 0 < f p) (hq : f q < 0) :
    f p / (f p - f q) < 1 := by
  apply (div_lt_one (by linarith : 0 < f p - f q)).mpr
  linarith
theorem parameter_mem_Icc (hp : 0 < f p) (hq : f q < 0) :
    f p / (f p - f q) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(parameter_pos f p q hp hq).le, (parameter_lt_one f p q hp hq).le⟩
theorem mem_segment (hp : 0 < f p) (hq : f q < 0) :
    affineCutPoint f p q ∈ segment ℝ p q := by
  rw [segment_eq_image_lineMap]
  exact ⟨f p / (f p - f q), parameter_mem_Icc f p q hp hq, rfl⟩
@[simp] theorem apply_eq_zero (hp : 0 < f p) (hq : f q < 0) :
    f (affineCutPoint f p q) = 0 := by
  rw [affineCutPoint, f.apply_lineMap, AffineMap.lineMap_apply_module]
  have hden : f p - f q ≠ 0 := by linarith
  field_simp [hden]
  ring
theorem ne_left (hp : 0 < f p) (hq : f q < 0) : affineCutPoint f p q ≠ p := by
  intro h
  have := congrArg f h
  rw [apply_eq_zero f p q hp hq] at this
  linarith
theorem ne_right (hp : 0 < f p) (hq : f q < 0) : affineCutPoint f p q ≠ q := by
  intro h
  have := congrArg f h
  rw [apply_eq_zero f p q hp hq] at this
  linarith
theorem eq_reverse (hp : 0 < f p) (hq : f q < 0) :
    affineCutPoint f p q = affineCutPoint f q p := by
  unfold affineCutPoint
  rw [← AffineMap.lineMap_apply_one_sub p q]
  congr 1
  have hden : f p - f q ≠ 0 := by linarith
  have hden' : f q - f p ≠ 0 := by linarith
  field_simp [hden, hden']
  ring
theorem eq_of_mem_segment_of_apply_eq_zero (hp : 0 < f p) (hq : f q < 0)
    {x : Plane} (hx : x ∈ segment ℝ p q) (hfx : f x = 0) :
    x = affineCutPoint f p q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [f.apply_lineMap, AffineMap.lineMap_apply_module] at hfx
  have hden : f p - f q ≠ 0 := by linarith
  unfold affineCutPoint
  congr 1
  apply (eq_div_iff hden).mpr
  simp only [smul_eq_mul] at hfx
  linarith
theorem neg (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) :
    affineCutPoint (-f) p q = affineCutPoint f p q := by
  unfold affineCutPoint
  congr 1
  simp only [AffineMap.coe_neg, Pi.neg_apply]
  by_cases h : f p - f q = 0
  · have hpq : f p = f q := sub_eq_zero.mp h
    rw [hpq]
    simp
  · have hneg : -f p + f q ≠ 0 := by
      intro hneg
      apply h
      linarith
    field_simp [h, hneg]
    ring
end affineCutPoint
def standardTrianglePosition : Fin 3 → Plane :=
  ![planePoint 0 0, planePoint 1 0, planePoint 0 1]
theorem standardTrianglePosition_affineIndependent :
    AffineIndependent ℝ standardTrianglePosition := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  norm_num [standardTrianglePosition, planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
noncomputable def triangleCutParameter (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) : ℝ :=
  f p / (f p - f q)
noncomputable def triangleLineSplitMesh (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p)
    (f : Plane →ᵃ[ℝ] ℝ) (hp0 : 0 < f (p 0)) (hp1 : f (p 1) < 0)
    (hp2 : f (p 2) < 0) : TriangleMesh :=
  let a := triangleCutParameter f (p 0) (p 1)
  let b := triangleCutParameter f (p 0) (p 2)
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f (p 0) (p 1) hp0 hp1)
    (affineCutPoint.parameter_lt_one f (p 0) (p 1) hp0 hp1)
    (affineCutPoint.parameter_pos f (p 0) (p 2) hp0 hp2)
    (affineCutPoint.parameter_lt_one f (p 0) (p 2) hp0 hp2)
  R.mapAffineEquiv
    (triangleAffineEquiv standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp)
theorem triangleLineSplitMesh_support (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p)
    (f : Plane →ᵃ[ℝ] ℝ) (hp0 : 0 < f (p 0)) (hp1 : f (p 1) < 0)
    (hp2 : f (p 2) < 0) :
    (triangleLineSplitMesh p hp f hp0 hp1 hp2).toPlaneComplex.support =
      convexHull ℝ (Set.range p) := by
  let a := triangleCutParameter f (p 0) (p 1)
  let b := triangleCutParameter f (p 0) (p 2)
  have ha0 : 0 < a := affineCutPoint.parameter_pos f (p 0) (p 1) hp0 hp1
  have ha1 : a < 1 := affineCutPoint.parameter_lt_one f (p 0) (p 1) hp0 hp1
  have hb0 : 0 < b := affineCutPoint.parameter_pos f (p 0) (p 2) hp0 hp2
  have hb1 : b < 1 := affineCutPoint.parameter_lt_one f (p 0) (p 2) hp0 hp2
  change ((referenceSplitMesh a b ha0 ha1 hb0 hb1).mapAffineEquiv
    (triangleAffineEquiv standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp)).toPlaneComplex.support = _
  rw [TriangleMesh.mapAffineEquiv_support,
    referenceSplitMesh_support a b ha0 ha1 hb0 hb1]
  exact triangleAffineEquiv_image_convexHull standardTrianglePosition p
    standardTrianglePosition_affineIndependent hp
namespace TriangleMesh
variable (M : TriangleMesh) (f : Plane →ᵃ[ℝ] ℝ)
abbrev Triangle := {t : Finset M.Vertex // t ∈ M.triangles}
noncomputable def triangleEquiv (t : M.Triangle) : t.1 ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, M.card_triangle t.1 t.2])
noncomputable def orderedVertex (t : M.Triangle) : Fin 3 → M.Vertex :=
  fun i => ((M.triangleEquiv t).symm i).1
theorem orderedVertex_injective (t : M.Triangle) :
    Function.Injective (M.orderedVertex t) := by
  intro i j hij
  exact (M.triangleEquiv t).symm.injective (Subtype.ext hij)
theorem range_orderedVertex (t : M.Triangle) :
    Set.range (M.orderedVertex t) = (t.1 : Set M.Vertex) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ((M.triangleEquiv t).symm i).2
  · intro hv
    let vt : t.1 := ⟨v, hv⟩
    exact ⟨M.triangleEquiv t vt, by
      simp only [orderedVertex, Equiv.symm_apply_apply, vt]⟩
theorem orderedVertex_mem (t : M.Triangle) (i : Fin 3) : M.orderedVertex t i ∈ t.1 := by
  have h : M.orderedVertex t i ∈ Set.range (M.orderedVertex t) := Set.mem_range_self i
  rwa [M.range_orderedVertex t] at h
theorem orderedVertex_affineIndependent (t : M.Triangle) :
    AffineIndependent ℝ (M.position ∘ M.orderedVertex t) := by
  let e : Fin 3 ≃ t.1 := (M.triangleEquiv t).symm
  have h := (affineIndependent_equiv e).mpr (M.affineIndependent_triangle t.1 t.2)
  have heq : ((fun v : t.1 => M.position v) ∘ e) =
      M.position ∘ M.orderedVertex t := by
    rfl
  rw [← heq]
  exact h
noncomputable def crossingPairs : Finset (M.Vertex × M.Vertex) :=
  (Finset.univ ×ˢ Finset.univ).filter fun uv =>
    f (M.position uv.1) * f (M.position uv.2) < 0
noncomputable def pairCutPosition (u v : M.Vertex) : Plane :=
  affineCutPoint f (M.position u) (M.position v)
noncomputable def refinementPoints : Finset Plane :=
  Finset.univ.image M.position ∪
    (M.crossingPairs f).image fun uv => M.pairCutPosition f uv.1 uv.2
abbrev RefinedVertex := {p : Plane // p ∈ M.refinementPoints f}
noncomputable def oldRefinedVertex (v : M.Vertex) : M.RefinedVertex f :=
  ⟨M.position v, by
    unfold refinementPoints
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
noncomputable def cutRefinedVertex (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) : M.RefinedVertex f :=
  ⟨M.pairCutPosition f u v, by
    unfold refinementPoints
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨(u, v), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩, rfl⟩⟩
@[simp] theorem oldRefinedVertex_val (v : M.Vertex) :
    (M.oldRefinedVertex f v : Plane) = M.position v := rfl
@[simp] theorem cutRefinedVertex_val (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    (M.cutRefinedVertex f u v huv : Plane) = M.pairCutPosition f u v := rfl
theorem pairCutPosition_eq_reverse (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    M.pairCutPosition f u v = M.pairCutPosition f v u := by
  rcases mul_neg_iff.mp huv with huv | huv
  · exact affineCutPoint.eq_reverse f (M.position u) (M.position v) huv.1 huv.2
  · exact (affineCutPoint.eq_reverse f (M.position v) (M.position u) huv.2 huv.1).symm
theorem pairCutPosition_apply_eq_zero (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    f (M.pairCutPosition f u v) = 0 := by
  rcases mul_neg_iff.mp huv with huv | huv
  · exact affineCutPoint.apply_eq_zero f (M.position u) (M.position v) huv.1 huv.2
  · rw [M.pairCutPosition_eq_reverse f u v (mul_neg_iff.mpr (Or.inr huv))]
    exact affineCutPoint.apply_eq_zero f (M.position v) (M.position u) huv.2 huv.1
theorem crossingPairs_neg : M.crossingPairs (-f) = M.crossingPairs f := by
  classical
  unfold crossingPairs
  apply Finset.filter_congr
  intro uv huv
  simp only [AffineMap.coe_neg, Pi.neg_apply]
  ring_nf
theorem refinementPoints_neg : M.refinementPoints (-f) = M.refinementPoints f := by
  classical
  unfold refinementPoints pairCutPosition
  rw [M.crossingPairs_neg f]
  congr 1
  apply Finset.image_congr
  intro uv huv
  exact affineCutPoint.neg f (M.position uv.1) (M.position uv.2)
noncomputable def refinedVertexNegEquiv : M.RefinedVertex (-f) ≃ M.RefinedVertex f where
  toFun v := ⟨v.1, by rw [← M.refinementPoints_neg f]; exact v.2⟩
  invFun v := ⟨v.1, by rw [M.refinementPoints_neg f]; exact v.2⟩
  left_inv v := Subtype.ext rfl
  right_inv v := Subtype.ext rfl
@[simp] theorem refinedVertexNegEquiv_val (v : M.RefinedVertex (-f)) :
    (M.refinedVertexNegEquiv f v : Plane) = v := rfl
noncomputable def strictModelVertex (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) : Fin 5 → M.RefinedVertex f :=
  ![M.oldRefinedVertex f (M.orderedVertex t 0),
    M.oldRefinedVertex f (M.orderedVertex t 1),
    M.oldRefinedVertex f (M.orderedVertex t 2),
    M.cutRefinedVertex f (M.orderedVertex t 0) (M.orderedVertex t 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩)),
    M.cutRefinedVertex f (M.orderedVertex t 0) (M.orderedVertex t 2)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))]
noncomputable def strictModelPosition (p : Fin 3 → Plane) (f : Plane →ᵃ[ℝ] ℝ) : Fin 5 → Plane :=
  ![p 0, p 1, p 2, affineCutPoint f (p 0) (p 1), affineCutPoint f (p 0) (p 2)]
theorem strictModelVertex_val (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) (i : Fin 5) :
    (M.strictModelVertex f t h0 h1 h2 i : Plane) =
      strictModelPosition (M.position ∘ M.orderedVertex t) f i := by
  fin_cases i <;> rfl
theorem strictModelPosition_eq_affineReference (p : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (_ : 0 < f (p 0)) (_ : f (p 1) < 0)
    (_ : f (p 2) < 0) (i : Fin 5) :
    strictModelPosition p f i =
      triangleAffineEquiv standardTrianglePosition p standardTrianglePosition_affineIndependent hp
        (referenceSplitPosition (triangleCutParameter f (p 0) (p 1))
          (triangleCutParameter f (p 0) (p 2)) i) := by
  let e := triangleAffineEquiv standardTrianglePosition p
    standardTrianglePosition_affineIndependent hp
  fin_cases i
  · simp only [strictModelPosition, referenceSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 1).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 2).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    change affineCutPoint f (p 0) (p 1) =
      e (planePoint (triangleCutParameter f (p 0) (p 1)) 0)
    rw [show planePoint (triangleCutParameter f (p 0) (p 1)) 0 =
        AffineMap.lineMap (standardTrianglePosition 0) (standardTrianglePosition 1)
          (triangleCutParameter f (p 0) (p 1)) by
      ext j; fin_cases j <;> simp [standardTrianglePosition, planePoint,
        AffineMap.lineMap_apply_module]]
    exact (triangleAffineEquiv_apply_lineMap standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0 1
        (triangleCutParameter f (p 0) (p 1))).symm
  · simp only [strictModelPosition, referenceSplitPosition]
    change affineCutPoint f (p 0) (p 2) =
      e (planePoint 0 (triangleCutParameter f (p 0) (p 2)))
    rw [show planePoint 0 (triangleCutParameter f (p 0) (p 2)) =
        AffineMap.lineMap (standardTrianglePosition 0) (standardTrianglePosition 2)
          (triangleCutParameter f (p 0) (p 2)) by
      ext j; fin_cases j <;> simp [standardTrianglePosition, planePoint,
        AffineMap.lineMap_apply_module]]
    exact (triangleAffineEquiv_apply_lineMap standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0 2
        (triangleCutParameter f (p 0) (p 2))).symm
noncomputable def strictLocalEmbedding (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) : Fin 5 ↪ M.RefinedVertex f where
  toFun := M.strictModelVertex f t h0 h1 h2
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.strictModelVertex_val f t h0 h1 h2,
      M.strictModelVertex_val f t h0 h1 h2,
      strictModelPosition_eq_affineReference f _ (M.orderedVertex_affineIndependent t) h0 h1 h2,
      strictModelPosition_eq_affineReference f _ (M.orderedVertex_affineIndependent t) h0 h1 h2]
      at hpos
    apply (referenceSplitPosition_injective
      (affineCutPoint.parameter_pos f _ _ h0 h1)
      (affineCutPoint.parameter_lt_one f _ _ h0 h1)
      (affineCutPoint.parameter_pos f _ _ h0 h2)
      (affineCutPoint.parameter_lt_one f _ _ h0 h2))
    exact (triangleAffineEquiv standardTrianglePosition (M.position ∘ M.orderedVertex t)
      standardTrianglePosition_affineIndependent
        (M.orderedVertex_affineIndependent t)).injective hpos
noncomputable def strictLocalMesh (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) : TriangleMesh :=
  let a := triangleCutParameter f (M.position (M.orderedVertex t 0))
    (M.position (M.orderedVertex t 1))
  let b := triangleCutParameter f (M.position (M.orderedVertex t 0))
    (M.position (M.orderedVertex t 2))
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    (affineCutPoint.parameter_pos f _ _ h0 h2)
    (affineCutPoint.parameter_lt_one f _ _ h0 h2)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ M.orderedVertex t)
    standardTrianglePosition_affineIndependent (M.orderedVertex_affineIndependent t)
  (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.strictLocalEmbedding f t h0 h1 h2) (by
      intro i
      calc
        ((M.strictLocalEmbedding f t h0 h1 h2 i : M.RefinedVertex f) : Plane) =
            strictModelPosition (M.position ∘ M.orderedVertex t) f i :=
          M.strictModelVertex_val f t h0 h1 h2 i
        _ = e (referenceSplitPosition a b i) :=
          strictModelPosition_eq_affineReference f _ (M.orderedVertex_affineIndependent t)
            h0 h1 h2 i
        _ = (R.mapAffineEquiv e).position i := rfl)
theorem strictLocalMesh_support (t : M.Triangle)
    (h0 : 0 < f (M.position (M.orderedVertex t 0)))
    (h1 : f (M.position (M.orderedVertex t 1)) < 0)
    (h2 : f (M.position (M.orderedVertex t 2)) < 0) :
    (M.strictLocalMesh f t h0 h1 h2).toPlaneComplex.support =
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  let a := triangleCutParameter f (M.position (M.orderedVertex t 0))
    (M.position (M.orderedVertex t 1))
  let b := triangleCutParameter f (M.position (M.orderedVertex t 0))
    (M.position (M.orderedVertex t 2))
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    (affineCutPoint.parameter_pos f _ _ h0 h2)
    (affineCutPoint.parameter_lt_one f _ _ h0 h2)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ M.orderedVertex t)
    standardTrianglePosition_affineIndependent (M.orderedVertex_affineIndependent t)
  rw [show M.strictLocalMesh f t h0 h1 h2 =
      (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane)
        Subtype.val_injective (M.strictLocalEmbedding f t h0 h1 h2) (by
          intro i
          calc
            ((M.strictLocalEmbedding f t h0 h1 h2 i : M.RefinedVertex f) : Plane) =
                strictModelPosition (M.position ∘ M.orderedVertex t) f i :=
              M.strictModelVertex_val f t h0 h1 h2 i
            _ = e (referenceSplitPosition a b i) :=
              strictModelPosition_eq_affineReference f _
                (M.orderedVertex_affineIndependent t) h0 h1 h2 i
            _ = (R.mapAffineEquiv e).position i := rfl) by rfl]
  erw [TriangleMesh.reindex_support, TriangleMesh.mapAffineEquiv_support,
    referenceSplitMesh_support]
  change e '' convexHull ℝ (Set.range standardTrianglePosition) =
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex))
  have hrange : Set.range (M.position ∘ M.orderedVertex t) =
      M.position '' (t.1 : Set M.Vertex) := by
    rw [Set.range_comp, M.range_orderedVertex t]
  rw [← hrange]
  exact triangleAffineEquiv_image_convexHull standardTrianglePosition
    (M.position ∘ M.orderedVertex t) standardTrianglePosition_affineIndependent
      (M.orderedVertex_affineIndependent t)
noncomputable def strictNegativeLocalMesh (t : M.Triangle)
    (h0 : f (M.position (M.orderedVertex t 0)) < 0)
    (h1 : 0 < f (M.position (M.orderedVertex t 1)))
    (h2 : 0 < f (M.position (M.orderedVertex t 2))) : TriangleMesh :=
  let N := M.strictLocalMesh (-f) t (by simpa) (by simpa) (by simpa)
  N.reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl)
theorem strictNegativeLocalMesh_support (t : M.Triangle)
    (h0 : f (M.position (M.orderedVertex t 0)) < 0)
    (h1 : 0 < f (M.position (M.orderedVertex t 1)))
    (h2 : 0 < f (M.position (M.orderedVertex t 2))) :
    (M.strictNegativeLocalMesh f t h0 h1 h2).toPlaneComplex.support =
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  rw [show M.strictNegativeLocalMesh f t h0 h1 h2 =
      (M.strictLocalMesh (-f) t (by simpa) (by simpa) (by simpa)).reindex
        ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
        (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl) by rfl]
  erw [TriangleMesh.reindex_support]
  exact M.strictLocalMesh_support (-f) t (by simpa) (by simpa) (by simpa)
noncomputable def strictVertices (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : Fin 5 → M.RefinedVertex f :=
  ![M.oldRefinedVertex f (v 0), M.oldRefinedVertex f (v 1), M.oldRefinedVertex f (v 2),
    M.cutRefinedVertex f (v 0) (v 1) (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩)),
    M.cutRefinedVertex f (v 0) (v 2) (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))]
theorem strictVertices_val (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 5) :
    (M.strictVertices f v h0 h1 h2 i : Plane) = strictModelPosition (M.position ∘ v) f i := by
  fin_cases i <;> rfl
noncomputable def strictVerticesEmbedding (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : Fin 5 ↪ M.RefinedVertex f where
  toFun := M.strictVertices f v h0 h1 h2
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.strictVertices_val f v h0 h1 h2, M.strictVertices_val f v h0 h1 h2,
      strictModelPosition_eq_affineReference f _ hv h0 h1 h2,
      strictModelPosition_eq_affineReference f _ hv h0 h1 h2] at hpos
    apply referenceSplitPosition_injective
      (affineCutPoint.parameter_pos f _ _ h0 h1)
      (affineCutPoint.parameter_lt_one f _ _ h0 h1)
      (affineCutPoint.parameter_pos f _ _ h0 h2)
      (affineCutPoint.parameter_lt_one f _ _ h0 h2)
    exact (triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
      standardTrianglePosition_affineIndependent hv).injective hpos
noncomputable abbrev strictMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : TriangleMesh :=
  let a := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let b := triangleCutParameter f (M.position (v 0)) (M.position (v 2))
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    (affineCutPoint.parameter_pos f _ _ h0 h2)
    (affineCutPoint.parameter_lt_one f _ _ h0 h2)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.strictVerticesEmbedding f v hv h0 h1 h2) (by
      intro i
      calc
        ((M.strictVerticesEmbedding f v hv h0 h1 h2 i : M.RefinedVertex f) : Plane) =
            strictModelPosition (M.position ∘ v) f i := M.strictVertices_val f v h0 h1 h2 i
        _ = e (referenceSplitPosition a b i) :=
          strictModelPosition_eq_affineReference f _ hv h0 h1 h2 i
        _ = (R.mapAffineEquiv e).position i := rfl)
theorem strictMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    (M.strictMeshFor f v hv h0 h1 h2).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  let a := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let b := triangleCutParameter f (M.position (v 0)) (M.position (v 2))
  let R := referenceSplitMesh a b
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    (affineCutPoint.parameter_pos f _ _ h0 h2)
    (affineCutPoint.parameter_lt_one f _ _ h0 h2)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  rw [show M.strictMeshFor f v hv h0 h1 h2 =
      (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane)
        Subtype.val_injective (M.strictVerticesEmbedding f v hv h0 h1 h2) (by
          intro i
          calc
            ((M.strictVerticesEmbedding f v hv h0 h1 h2 i : M.RefinedVertex f) : Plane) =
                strictModelPosition (M.position ∘ v) f i :=
              M.strictVertices_val f v h0 h1 h2 i
            _ = e (referenceSplitPosition a b i) :=
              strictModelPosition_eq_affineReference f _ hv h0 h1 h2 i
            _ = (R.mapAffineEquiv e).position i := rfl) by rfl]
  erw [TriangleMesh.reindex_support, TriangleMesh.mapAffineEquiv_support,
    referenceSplitMesh_support]
  change e '' convexHull ℝ (Set.range standardTrianglePosition) =
    convexHull ℝ (Set.range (M.position ∘ v))
  exact triangleAffineEquiv_image_convexHull standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
noncomputable abbrev strictNegativeMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) : TriangleMesh :=
  let N := M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)
  N.reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl)
theorem strictNegativeMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) :
    (M.strictNegativeMeshFor f v hv h0 h1 h2).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.strictNegativeMeshFor f v hv h0 h1 h2 =
      (M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)).reindex
        ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
        (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl) by rfl]
  erw [TriangleMesh.reindex_support]
  exact M.strictMeshFor_support (-f) v hv (by simpa) (by simpa) (by simpa)
noncomputable def edgeModelPosition (p : Fin 3 → Plane) (f : Plane →ᵃ[ℝ] ℝ) : Fin 4 → Plane :=
  ![p 0, p 1, p 2, affineCutPoint f (p 0) (p 1)]
theorem edgeModelPosition_eq_affineReference (p : Fin 3 → Plane)
    (hp : AffineIndependent ℝ p) (_ : 0 < f (p 0)) (_ : f (p 1) < 0)
    (i : Fin 4) :
    edgeModelPosition p f i =
      triangleAffineEquiv standardTrianglePosition p standardTrianglePosition_affineIndependent hp
        (referenceEdgeSplitPosition (triangleCutParameter f (p 0) (p 1)) i) := by
  let e := triangleAffineEquiv standardTrianglePosition p
    standardTrianglePosition_affineIndependent hp
  fin_cases i
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0).symm
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 1).symm
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    exact (triangleAffineEquiv_apply standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 2).symm
  · simp only [edgeModelPosition, referenceEdgeSplitPosition]
    change affineCutPoint f (p 0) (p 1) =
      e (planePoint (triangleCutParameter f (p 0) (p 1)) 0)
    rw [show planePoint (triangleCutParameter f (p 0) (p 1)) 0 =
        AffineMap.lineMap (standardTrianglePosition 0) (standardTrianglePosition 1)
          (triangleCutParameter f (p 0) (p 1)) by
      ext j; fin_cases j <;> simp [standardTrianglePosition, planePoint,
        AffineMap.lineMap_apply_module]]
    exact (triangleAffineEquiv_apply_lineMap standardTrianglePosition p
      standardTrianglePosition_affineIndependent hp 0 1
        (triangleCutParameter f (p 0) (p 1))).symm
noncomputable def edgeVertices (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Fin 4 → M.RefinedVertex f :=
  ![M.oldRefinedVertex f (v 0), M.oldRefinedVertex f (v 1), M.oldRefinedVertex f (v 2),
    M.cutRefinedVertex f (v 0) (v 1) (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))]
theorem edgeVertices_val (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) (i : Fin 4) :
    (M.edgeVertices f v h0 h1 i : Plane) = edgeModelPosition (M.position ∘ v) f i := by
  fin_cases i <;> rfl
noncomputable def edgeVerticesEmbedding (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Fin 4 ↪ M.RefinedVertex f where
  toFun := M.edgeVertices f v h0 h1
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.edgeVertices_val f v h0 h1, M.edgeVertices_val f v h0 h1,
      edgeModelPosition_eq_affineReference f _ hv h0 h1,
      edgeModelPosition_eq_affineReference f _ hv h0 h1] at hpos
    apply referenceEdgeSplitPosition_injective
      (affineCutPoint.parameter_pos f _ _ h0 h1)
      (affineCutPoint.parameter_lt_one f _ _ h0 h1)
    exact (triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
      standardTrianglePosition_affineIndependent hv).injective hpos
noncomputable abbrev edgeMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) : TriangleMesh :=
  let c := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let R := referenceEdgeSplitMesh c
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.edgeVerticesEmbedding f v hv h0 h1) (by
      intro i
      calc
        ((M.edgeVerticesEmbedding f v hv h0 h1 i : M.RefinedVertex f) : Plane) =
            edgeModelPosition (M.position ∘ v) f i := M.edgeVertices_val f v h0 h1 i
        _ = e (referenceEdgeSplitPosition c i) :=
          edgeModelPosition_eq_affineReference f _ hv h0 h1 i
        _ = (R.mapAffineEquiv e).position i := rfl)
theorem edgeMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    (M.edgeMeshFor f v hv h0 h1).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  let c := triangleCutParameter f (M.position (v 0)) (M.position (v 1))
  let R := referenceEdgeSplitMesh c
    (affineCutPoint.parameter_pos f _ _ h0 h1)
    (affineCutPoint.parameter_lt_one f _ _ h0 h1)
  let e := triangleAffineEquiv standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
  rw [show M.edgeMeshFor f v hv h0 h1 =
      (R.mapAffineEquiv e).reindex ((↑) : M.RefinedVertex f → Plane)
        Subtype.val_injective (M.edgeVerticesEmbedding f v hv h0 h1) (by
          intro i
          calc
            ((M.edgeVerticesEmbedding f v hv h0 h1 i : M.RefinedVertex f) : Plane) =
                edgeModelPosition (M.position ∘ v) f i := M.edgeVertices_val f v h0 h1 i
            _ = e (referenceEdgeSplitPosition c i) :=
              edgeModelPosition_eq_affineReference f _ hv h0 h1 i
            _ = (R.mapAffineEquiv e).position i := rfl) by rfl]
  erw [TriangleMesh.reindex_support, TriangleMesh.mapAffineEquiv_support,
    referenceEdgeSplitMesh_support]
  change e '' convexHull ℝ (Set.range standardTrianglePosition) =
    convexHull ℝ (Set.range (M.position ∘ v))
  exact triangleAffineEquiv_image_convexHull standardTrianglePosition (M.position ∘ v)
    standardTrianglePosition_affineIndependent hv
noncomputable abbrev edgeNegativeMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1))) : TriangleMesh :=
  let N := M.edgeMeshFor (-f) v hv (by simpa) (by simpa)
  N.reindex ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
    (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl)
theorem edgeNegativeMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1))) :
    (M.edgeNegativeMeshFor f v hv h0 h1).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.edgeNegativeMeshFor f v hv h0 h1 =
      (M.edgeMeshFor (-f) v hv (by simpa) (by simpa)).reindex
        ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
        (M.refinedVertexNegEquiv f).toEmbedding (fun _ => rfl) by rfl]
  erw [TriangleMesh.reindex_support]
  exact M.edgeMeshFor_support (-f) v hv (by simpa) (by simpa)
theorem orderedVertex_perm_affineIndependent (t : M.Triangle) (σ : Equiv.Perm (Fin 3)) :
    AffineIndependent ℝ (M.position ∘ M.orderedVertex t ∘ σ) := by
  exact (M.orderedVertex_affineIndependent t).comp_embedding σ.toEmbedding
theorem range_orderedVertex_perm (t : M.Triangle) (σ : Equiv.Perm (Fin 3)) :
    Set.range (M.position ∘ M.orderedVertex t ∘ σ) =
      M.position '' (t.1 : Set M.Vertex) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨M.orderedVertex t (σ i), ?_, rfl⟩
    have hmem : M.orderedVertex t (σ i) ∈ Set.range (M.orderedVertex t) :=
      Set.mem_range_self (σ i)
    rw [M.range_orderedVertex t] at hmem
    exact hmem
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Set.range (M.orderedVertex t) := by
      rw [M.range_orderedVertex t]
      exact hv
    obtain ⟨j, rfl⟩ := hv'
    exact ⟨σ.symm j, by simp⟩
structure PositiveStrictOrdering (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  positive : 0 < f (M.position (M.orderedVertex t (perm 0)))
  negative_one : f (M.position (M.orderedVertex t (perm 1))) < 0
  negative_two : f (M.position (M.orderedVertex t (perm 2))) < 0
structure NegativeStrictOrdering (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  negative : f (M.position (M.orderedVertex t (perm 0))) < 0
  positive_one : 0 < f (M.position (M.orderedVertex t (perm 1)))
  positive_two : 0 < f (M.position (M.orderedVertex t (perm 2)))
structure PositiveEdgeOrdering (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  positive : 0 < f (M.position (M.orderedVertex t (perm 0)))
  negative : f (M.position (M.orderedVertex t (perm 1))) < 0
  zero : f (M.position (M.orderedVertex t (perm 2))) = 0
structure NegativeEdgeOrdering (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  negative : f (M.position (M.orderedVertex t (perm 0))) < 0
  positive : 0 < f (M.position (M.orderedVertex t (perm 1)))
  zero : f (M.position (M.orderedVertex t (perm 2))) = 0
noncomputable def oldVerticesEmbedding (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v)) : Fin 3 ↪ M.RefinedVertex f where
  toFun i := M.oldRefinedVertex f (v i)
  inj' := by
    intro i j hij
    apply hv.injective
    exact congrArg Subtype.val hij
noncomputable abbrev unchangedMeshFor (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v)) : TriangleMesh :=
  (TriangleMesh.single (M.position ∘ v) hv).reindex
    ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
      (M.oldVerticesEmbedding f v hv) (fun _ => rfl)
theorem unchangedMeshFor_support (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v)) :
    (M.unchangedMeshFor f v hv).toPlaneComplex.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.unchangedMeshFor f v hv =
      (TriangleMesh.single (M.position ∘ v) hv).reindex
        ((↑) : M.RefinedVertex f → Plane) Subtype.val_injective
          (M.oldVerticesEmbedding f v hv) (fun _ => rfl) by rfl]
  erw [TriangleMesh.reindex_support, TriangleMesh.single_support]
noncomputable def localRefinementMesh (t : M.Triangle) : TriangleMesh := by
  classical
  exact if hp : Nonempty (M.PositiveStrictOrdering f t) then
    let o := Classical.choice hp
    M.strictMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.positive o.negative_one o.negative_two
  else if hn : Nonempty (M.NegativeStrictOrdering f t) then
    let o := Classical.choice hn
    M.strictNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.negative o.positive_one o.positive_two
  else if hep : Nonempty (M.PositiveEdgeOrdering f t) then
    let o := Classical.choice hep
    M.edgeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.positive o.negative
  else if hen : Nonempty (M.NegativeEdgeOrdering f t) then
    let o := Classical.choice hen
    M.edgeNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.negative o.positive
  else
    M.unchangedMeshFor f (M.orderedVertex t) (M.orderedVertex_affineIndependent t)
theorem localRefinementMesh_support (t : M.Triangle) :
    (M.localRefinementMesh f t).toPlaneComplex.support =
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  classical
  unfold localRefinementMesh
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    rw [M.strictMeshFor_support]
    exact congrArg (convexHull ℝ) (M.range_orderedVertex_perm t o.perm)
  · let o := Classical.choice hn
    rw [M.strictNegativeMeshFor_support]
    exact congrArg (convexHull ℝ) (M.range_orderedVertex_perm t o.perm)
  · let o := Classical.choice hep
    rw [M.edgeMeshFor_support]
    exact congrArg (convexHull ℝ) (M.range_orderedVertex_perm t o.perm)
  · let o := Classical.choice hen
    rw [M.edgeNegativeMeshFor_support]
    exact congrArg (convexHull ℝ) (M.range_orderedVertex_perm t o.perm)
  · rw [M.unchangedMeshFor_support]
    congr 1
    rw [Set.range_comp, M.range_orderedVertex t]
def IsMonochromatic (N : TriangleMesh) (f : Plane →ᵃ[ℝ] ℝ) : Prop :=
  ∀ s ∈ N.triangles,
    (∀ v ∈ s, 0 ≤ f (N.position v)) ∨ (∀ v ∈ s, f (N.position v) ≤ 0)
theorem IsMonochromatic.of_neg {N : TriangleMesh}
    (hN : N.IsMonochromatic (-f)) : N.IsMonochromatic f := by
  intro s hs
  rcases hN s hs with h | h
  · right
    intro v hv
    simpa using h v hv
  · left
    intro v hv
    simpa using h v hv
theorem IsMonochromatic.reindex {N : TriangleMesh} {V' : Type} [Fintype V']
    [DecidableEq V'] (position' : V' → Plane) (hposition_injective : Function.Injective position')
    (e : N.Vertex ↪ V') (hposition : ∀ v, position' (e v) = N.position v)
    (g : Plane →ᵃ[ℝ] ℝ) (hN : N.IsMonochromatic g) :
    (N.reindex position' hposition_injective e hposition).IsMonochromatic g := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rcases hN t ht with h | h
  · left
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change 0 ≤ g (position' (e w))
    rw [hposition]
    exact h w hw
  · right
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change g (position' (e w)) ≤ 0
    rw [hposition]
    exact h w hw
theorem strictVertices_f (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 5) :
    f (M.strictVertices f v h0 h1 h2 i : Plane) =
      ![f (M.position (v 0)), f (M.position (v 1)), f (M.position (v 2)), 0, 0] i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact M.pairCutPosition_apply_eq_zero f (v 0) (v 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))
  · exact M.pairCutPosition_apply_eq_zero f (v 0) (v 2)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))
theorem edgeVertices_f (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (hzero : f (M.position (v 2)) = 0) (i : Fin 4) :
    f (M.edgeVertices f v h0 h1 i : Plane) =
      ![f (M.position (v 0)), f (M.position (v 1)), 0, 0] i := by
  fin_cases i
  · rfl
  · rfl
  · exact hzero
  · exact M.pairCutPosition_apply_eq_zero f (v 0) (v 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))
def RefinedTrianglesMonochromatic (T : Finset (Finset (M.RefinedVertex f))) : Prop :=
  ∀ s ∈ T,
    (∀ x ∈ s, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ s, f (x : Plane) ≤ 0)
theorem strictTriangles_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    M.RefinedTrianglesMonochromatic f
      (referenceSplitTriangles.image fun t =>
        t.map (M.strictVerticesEmbedding f v hv h0 h1 h2)) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr' : r = {0, 3, 4} ∨ r = {1, 2, 3} ∨ r = {2, 3, 4} := by
    simpa only [referenceSplitTriangles, Finset.mem_insert, Finset.mem_singleton] using hr
  rcases hr' with rfl | rfl | rfl
  · left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h0.le
    · change 0 ≤ f (M.strictVertices f v h0 h1 h2 3 : Plane)
      rw [M.strictVertices_f f v h0 h1 h2]
      change 0 ≤ (0 : ℝ)
      norm_num
    · change 0 ≤ f (M.strictVertices f v h0 h1 h2 4 : Plane)
      rw [M.strictVertices_f f v h0 h1 h2]
      change 0 ≤ (0 : ℝ)
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h1.le
    · exact h2.le
    · change f (M.strictVertices f v h0 h1 h2 3 : Plane) ≤ 0
      rw [M.strictVertices_f f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h2.le
    · change f (M.strictVertices f v h0 h1 h2 3 : Plane) ≤ 0
      rw [M.strictVertices_f f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
    · change f (M.strictVertices f v h0 h1 h2 4 : Plane) ≤ 0
      rw [M.strictVertices_f f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
theorem edgeTriangles_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (hzero : f (M.position (v 2)) = 0) :
    M.RefinedTrianglesMonochromatic f
      (referenceEdgeSplitTriangles.image fun t =>
        t.map (M.edgeVerticesEmbedding f v hv h0 h1)) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr' : r = {0, 2, 3} ∨ r = {1, 2, 3} := by
    simpa only [referenceEdgeSplitTriangles, Finset.mem_insert,
      Finset.mem_singleton, or_false] using hr
  rcases hr' with rfl | rfl
  · left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h0.le
    · change 0 ≤ f (M.edgeVertices f v h0 h1 2 : Plane)
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change 0 ≤ (0 : ℝ)
      norm_num
    · change 0 ≤ f (M.edgeVertices f v h0 h1 3 : Plane)
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change 0 ≤ (0 : ℝ)
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h1.le
    · change f (M.edgeVertices f v h0 h1 2 : Plane) ≤ 0
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change (0 : ℝ) ≤ 0
      norm_num
    · change f (M.edgeVertices f v h0 h1 3 : Plane) ≤ 0
      rw [M.edgeVertices_f f v h0 h1 hzero]
      change (0 : ℝ) ≤ 0
      norm_num
def strictPatternTriangles {V : Type*} [DecidableEq V] (z : Fin 5 → V) :
    Finset (Finset V) :=
  {{z 0, z 3, z 4}, {z 1, z 2, z 3}, {z 2, z 3, z 4}}
def edgePatternTriangles {V : Type*} [DecidableEq V] (z : Fin 4 → V) :
    Finset (Finset V) :=
  {{z 0, z 2, z 3}, {z 1, z 2, z 3}}
theorem exists_index_of_mem_strictPattern {V : Type*} [DecidableEq V]
    (z : Fin 5 → V) {s : Finset V} (hs : s ∈ strictPatternTriangles z)
    {x : V} (hx : x ∈ s) : ∃ i, x = z i := by
  simp only [strictPatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
theorem exists_index_of_mem_edgePattern {V : Type*} [DecidableEq V]
    (z : Fin 4 → V) {s : Finset V} (hs : s ∈ edgePatternTriangles z)
    {x : V} (hx : x ∈ s) : ∃ i, x = z i := by
  simp only [edgePatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
theorem strictMeshFor_triangles (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    (M.strictMeshFor f v hv h0 h1 h2).triangles =
      strictPatternTriangles (M.strictVertices f v h0 h1 h2) := by
  ext s
  simp [strictMeshFor, strictPatternTriangles, referenceSplitMesh,
    referenceSplitTriangles, TriangleMesh.reindex, TriangleMesh.mapAffineEquiv,
    strictVerticesEmbedding] <;> rfl
theorem edgeMeshFor_triangles (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    (M.edgeMeshFor f v hv h0 h1).triangles =
      edgePatternTriangles (M.edgeVertices f v h0 h1) := by
  simp [edgeMeshFor, edgePatternTriangles, referenceEdgeSplitMesh,
    referenceEdgeSplitTriangles, TriangleMesh.reindex, TriangleMesh.mapAffineEquiv,
    edgeVerticesEmbedding] <;> rfl
theorem strictNegativeMeshFor_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) :
    M.RefinedTrianglesMonochromatic f
      (M.strictNegativeMeshFor f v hv h0 h1 h2).triangles := by
  intro s hs
  unfold strictNegativeMeshFor at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hm := M.strictTriangles_monochromatic (-f) v hv (by simpa) (by simpa) (by simpa) r
  have hr' : r ∈ referenceSplitTriangles.image (fun t ↦
      t.map (M.strictVerticesEmbedding (-f) v hv (by simpa) (by simpa) (by simpa))) := hr
  rcases hm hr' with hm | hm
  · right
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f ((M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)).position y) ≤ 0
    simpa only [strictMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonneg] using hm y hy
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ f ((M.strictMeshFor (-f) v hv (by simpa) (by simpa) (by simpa)).position y)
    simpa only [strictMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonpos] using hm y hy
theorem edgeNegativeMeshFor_monochromatic (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : f (M.position (v 2)) = 0) :
    M.RefinedTrianglesMonochromatic f
      (M.edgeNegativeMeshFor f v hv h0 h1).triangles := by
  intro s hs
  unfold edgeNegativeMeshFor at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hm := M.edgeTriangles_monochromatic (-f) v hv (by simpa) (by simpa) (by simpa) r
  have hr' : r ∈ referenceEdgeSplitTriangles.image (fun t ↦
      t.map (M.edgeVerticesEmbedding (-f) v hv (by simpa) (by simpa))) := hr
  rcases hm hr' with hm | hm
  · right
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f ((M.edgeMeshFor (-f) v hv (by simpa) (by simpa)).position y) ≤ 0
    simpa only [edgeMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonneg] using hm y hy
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ f ((M.edgeMeshFor (-f) v hv (by simpa) (by simpa)).position y)
    simpa only [edgeMeshFor, TriangleMesh.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonpos] using hm y hy
theorem strictPattern_monochromatic_positive (z : Fin 5 → M.RefinedVertex f)
    (h0 : 0 ≤ f (z 0 : Plane)) (h1 : f (z 1 : Plane) ≤ 0)
    (h2 : f (z 2 : Plane) ≤ 0) (h3 : f (z 3 : Plane) = 0)
    (h4 : f (z 4 : Plane) = 0) :
    M.RefinedTrianglesMonochromatic f (strictPatternTriangles z) := by
  intro s hs
  simp only [strictPatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
theorem strictPattern_monochromatic_negative (z : Fin 5 → M.RefinedVertex f)
    (h0 : f (z 0 : Plane) ≤ 0) (h1 : 0 ≤ f (z 1 : Plane))
    (h2 : 0 ≤ f (z 2 : Plane)) (h3 : f (z 3 : Plane) = 0)
    (h4 : f (z 4 : Plane) = 0) :
    M.RefinedTrianglesMonochromatic f (strictPatternTriangles z) := by
  intro s hs
  simp only [strictPatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
theorem edgePattern_monochromatic_positive (z : Fin 4 → M.RefinedVertex f)
    (h0 : 0 ≤ f (z 0 : Plane)) (h1 : f (z 1 : Plane) ≤ 0)
    (h2 : f (z 2 : Plane) = 0) (h3 : f (z 3 : Plane) = 0) :
    M.RefinedTrianglesMonochromatic f (edgePatternTriangles z) := by
  intro s hs
  simp only [edgePatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
theorem edgePattern_monochromatic_negative (z : Fin 4 → M.RefinedVertex f)
    (h0 : f (z 0 : Plane) ≤ 0) (h1 : 0 ≤ f (z 1 : Plane))
    (h2 : f (z 2 : Plane) = 0) (h3 : f (z 3 : Plane) = 0) :
    M.RefinedTrianglesMonochromatic f (edgePatternTriangles z) := by
  intro s hs
  simp only [edgePatternTriangles, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
private theorem same_closed_side_of_pairwise_products {a b c : ℝ}
    (hab : 0 ≤ a * b) (hac : 0 ≤ a * c) (hbc : 0 ≤ b * c) :
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ c
      · exact Or.inl ⟨ha, hb, hc⟩
      · have hc' : c < 0 := lt_of_not_ge hc
        have ha0 : a = 0 := by nlinarith [hac]
        have hb0 : b = 0 := by nlinarith [hbc]
        exact Or.inr ⟨ha0.le, hb0.le, hc'.le⟩
    · have hb' : b < 0 := lt_of_not_ge hb
      have ha0 : a = 0 := by nlinarith [hab]
      have hc : c ≤ 0 := by
        by_contra hc
        have hc' : 0 < c := lt_of_not_ge hc
        nlinarith [hbc]
      exact Or.inr ⟨ha0.le, hb'.le, hc⟩
  · have ha' : a < 0 := lt_of_not_ge ha
    have hb : b ≤ 0 := by
      by_contra hb
      have hb' : 0 < b := lt_of_not_ge hb
      nlinarith [hab]
    have hc : c ≤ 0 := by
      by_contra hc
      have hc' : 0 < c := lt_of_not_ge hc
      nlinarith [hac]
    exact Or.inr ⟨ha'.le, hb, hc⟩
private theorem signs_of_two_crossings {a b c : ℝ}
    (hab : a * b < 0) (hac : a * c < 0) :
    (0 < a ∧ b < 0 ∧ c < 0) ∨ (a < 0 ∧ 0 < b ∧ 0 < c) := by
  rcases mul_neg_iff.mp hab with hab | hab
  · rcases mul_neg_iff.mp hac with hac | hac
    · exact Or.inl ⟨hab.1, hab.2, hac.2⟩
    · linarith
  · rcases mul_neg_iff.mp hac with hac | hac
    · linarith
    · exact Or.inr ⟨hab.1, hab.2, hac.2⟩
private theorem third_eq_zero_of_one_crossing {a b c : ℝ}
    (hab : a * b < 0) (hac : ¬ a * c < 0) (hbc : ¬ b * c < 0) : c = 0 := by
  rcases mul_neg_iff.mp hab with hab | hab
  · by_contra hc
    rcases lt_or_gt_of_ne hc with hc | hc
    · exact hac (mul_neg_of_pos_of_neg hab.1 hc)
    · exact hbc (mul_neg_of_neg_of_pos hab.2 hc)
  · by_contra hc
    rcases lt_or_gt_of_ne hc with hc | hc
    · exact hbc (mul_neg_of_pos_of_neg hab.2 hc)
    · exact hac (mul_neg_of_neg_of_pos hab.1 hc)
noncomputable def localOldVertex (t : M.Triangle) (i : Fin 3) : M.RefinedVertex f :=
  M.oldRefinedVertex f (M.orderedVertex t i)
noncomputable def localCutVertex (t : M.Triangle) (i j : Fin 3)
    (hij : f (M.position (M.orderedVertex t i)) *
      f (M.position (M.orderedVertex t j)) < 0) : M.RefinedVertex f :=
  M.cutRefinedVertex f (M.orderedVertex t i) (M.orderedVertex t j) hij
@[simp] theorem localOldVertex_val (t : M.Triangle) (i : Fin 3) :
    (M.localOldVertex f t i : Plane) = M.position (M.orderedVertex t i) := rfl
theorem localCutVertex_apply_eq_zero (t : M.Triangle) (i j : Fin 3)
    (hij : f (M.position (M.orderedVertex t i)) *
      f (M.position (M.orderedVertex t j)) < 0) :
    f (M.localCutVertex f t i j hij : Plane) = 0 :=
  M.pairCutPosition_apply_eq_zero f _ _ hij
private theorem pairwise_nonnegative_of_no_orderings (t : M.Triangle)
    (hp : ¬ Nonempty (M.PositiveStrictOrdering f t))
    (hn : ¬ Nonempty (M.NegativeStrictOrdering f t))
    (hep : ¬ Nonempty (M.PositiveEdgeOrdering f t))
    (hen : ¬ Nonempty (M.NegativeEdgeOrdering f t)) :
    0 ≤ f (M.position (M.orderedVertex t 0)) * f (M.position (M.orderedVertex t 1)) ∧
    0 ≤ f (M.position (M.orderedVertex t 0)) * f (M.position (M.orderedVertex t 2)) ∧
    0 ≤ f (M.position (M.orderedVertex t 1)) * f (M.position (M.orderedVertex t 2)) := by
  let a := f (M.position (M.orderedVertex t 0))
  let b := f (M.position (M.orderedVertex t 1))
  let c := f (M.position (M.orderedVertex t 2))
  have h01 : ¬ a * b < 0 := by
    intro hab
    rcases mul_neg_iff.mp hab with hab | hab
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · apply hp
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hep
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hn
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hab.2
        · simpa [a, Equiv.swap_apply_def] using hab.1
        · simpa [c, Equiv.swap_apply_def] using hc
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · apply hp
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hab.2
        · simpa [a, Equiv.swap_apply_def] using hab.1
        · simpa [c, Equiv.swap_apply_def] using hc
      · apply hen
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hn
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
  have h02 : ¬ a * c < 0 := by
    intro hac
    rcases mul_neg_iff.mp hac with hac | hac
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · apply hp
        exact ⟨⟨Equiv.refl _, hac.1, hb, hac.2⟩⟩
      · apply hep
        refine ⟨⟨Equiv.swap 1 2, ?_, ?_, ?_⟩⟩
        · simpa [a, Equiv.swap_apply_def] using hac.1
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
      · apply hn
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
        · simpa [a, Equiv.swap_apply_def] using hac.1
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · apply hp
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
        · simpa [a, Equiv.swap_apply_def] using hac.1
      · apply hen
        refine ⟨⟨Equiv.swap 1 2, ?_, ?_, ?_⟩⟩
        · simpa [a, Equiv.swap_apply_def] using hac.1
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
      · apply hn
        exact ⟨⟨Equiv.refl _, hac.1, hb, hac.2⟩⟩
  have h12 : ¬ b * c < 0 := by
    intro hbc
    rcases mul_neg_iff.mp hbc with hbc | hbc
    · rcases lt_trichotomy a 0 with ha | ha | ha
      · apply hp
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
        · simpa [c, Equiv.swap_apply_def] using hbc.2
      · apply hen
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hn
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
    · rcases lt_trichotomy a 0 with ha | ha | ha
      · apply hp
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hep
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hn
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
        · simpa [c, Equiv.swap_apply_def] using hbc.2
  exact ⟨not_lt.mp h01, not_lt.mp h02, not_lt.mp h12⟩
noncomputable def localRefinementTriangles (t : M.Triangle) :
    Finset (Finset (M.RefinedVertex f)) := by
  let p : Fin 3 → Plane := M.position ∘ M.orderedVertex t
  let o : Fin 3 → M.RefinedVertex f := M.localOldVertex f t
  if h01 : f (p 0) * f (p 1) < 0 then
    let q01 := M.localCutVertex f t 0 1 h01
    if h02 : f (p 0) * f (p 2) < 0 then
      let q02 := M.localCutVertex f t 0 2 h02
      exact strictPatternTriangles ![o 0, o 1, o 2, q01, q02]
    else if h12 : f (p 1) * f (p 2) < 0 then
      let q12 := M.localCutVertex f t 1 2 h12
      exact strictPatternTriangles ![o 1, o 0, o 2, q01, q12]
    else
      exact edgePatternTriangles ![o 0, o 1, o 2, q01]
  else if h02 : f (p 0) * f (p 2) < 0 then
    let q02 := M.localCutVertex f t 0 2 h02
    if h12 : f (p 1) * f (p 2) < 0 then
      let q12 := M.localCutVertex f t 1 2 h12
      exact strictPatternTriangles ![o 2, o 0, o 1, q02, q12]
    else
      exact edgePatternTriangles ![o 0, o 2, o 1, q02]
  else if h12 : f (p 1) * f (p 2) < 0 then
    let q12 := M.localCutVertex f t 1 2 h12
    exact edgePatternTriangles ![o 1, o 2, o 0, q12]
  else
    exact {{o 0, o 1, o 2}}
theorem localRefinementTriangles_monochromatic (t : M.Triangle) :
    M.RefinedTrianglesMonochromatic f (M.localRefinementTriangles f t) := by
  classical
  unfold localRefinementTriangles
  dsimp only
  split_ifs with h01 h02 h12 h02' h12' h12''
  · rcases signs_of_two_crossings h01 h02 with h | h
    · apply M.strictPattern_monochromatic_positive
      · simpa using h.1.le
      · simpa using h.2.1.le
      · simpa using h.2.2.le
      · simpa using M.localCutVertex_apply_eq_zero f t 0 1 h01
      · simpa using M.localCutVertex_apply_eq_zero f t 0 2 h02
    · apply M.strictPattern_monochromatic_negative
      · simpa using h.1.le
      · simpa using h.2.1.le
      · simpa using h.2.2.le
      · simpa using M.localCutVertex_apply_eq_zero f t 0 1 h01
      · simpa using M.localCutVertex_apply_eq_zero f t 0 2 h02
  · have h10 : f (M.position (M.orderedVertex t 1)) *
        f (M.position (M.orderedVertex t 0)) < 0 := by simpa [mul_comm] using h01
    rcases signs_of_two_crossings h10 h12 with h | h
    · apply M.strictPattern_monochromatic_positive
      · simpa using h.1.le
      · simpa using h.2.1.le
      · simpa using h.2.2.le
      · simpa using M.localCutVertex_apply_eq_zero f t 0 1 h01
      · simpa using M.localCutVertex_apply_eq_zero f t 1 2 h12
    · apply M.strictPattern_monochromatic_negative
      · simpa using h.1.le
      · simpa using h.2.1.le
      · simpa using h.2.2.le
      · simpa using M.localCutVertex_apply_eq_zero f t 0 1 h01
      · simpa using M.localCutVertex_apply_eq_zero f t 1 2 h12
  · have hz := third_eq_zero_of_one_crossing h01 h02 h12
    rcases mul_neg_iff.mp h01 with h | h
    · apply M.edgePattern_monochromatic_positive
      · simpa using h.1.le
      · simpa using h.2.le
      · simpa using hz
      · simpa using M.localCutVertex_apply_eq_zero f t 0 1 h01
    · apply M.edgePattern_monochromatic_negative
      · simpa using h.1.le
      · simpa using h.2.le
      · simpa using hz
      · simpa using M.localCutVertex_apply_eq_zero f t 0 1 h01
  · have h20 : f (M.position (M.orderedVertex t 2)) *
        f (M.position (M.orderedVertex t 0)) < 0 := by simpa [mul_comm] using h02'
    have h21 : f (M.position (M.orderedVertex t 2)) *
        f (M.position (M.orderedVertex t 1)) < 0 := by simpa [mul_comm] using h12'
    rcases signs_of_two_crossings h20 h21 with h | h
    · apply M.strictPattern_monochromatic_positive
      · simpa using h.1.le
      · simpa using h.2.1.le
      · simpa using h.2.2.le
      · simpa using M.localCutVertex_apply_eq_zero f t 0 2 h02'
      · simpa using M.localCutVertex_apply_eq_zero f t 1 2 h12'
    · apply M.strictPattern_monochromatic_negative
      · simpa using h.1.le
      · simpa using h.2.1.le
      · simpa using h.2.2.le
      · simpa using M.localCutVertex_apply_eq_zero f t 0 2 h02'
      · simpa using M.localCutVertex_apply_eq_zero f t 1 2 h12'
  · have h21 : ¬ f (M.position (M.orderedVertex t 2)) *
        f (M.position (M.orderedVertex t 1)) < 0 := by simpa [mul_comm] using h12'
    have hz := third_eq_zero_of_one_crossing h02' h01 h21
    rcases mul_neg_iff.mp h02' with h | h
    · apply M.edgePattern_monochromatic_positive
      · simpa using h.1.le
      · simpa using h.2.le
      · simpa using hz
      · simpa using M.localCutVertex_apply_eq_zero f t 0 2 h02'
    · apply M.edgePattern_monochromatic_negative
      · simpa using h.1.le
      · simpa using h.2.le
      · simpa using hz
      · simpa using M.localCutVertex_apply_eq_zero f t 0 2 h02'
  · have h21 : f (M.position (M.orderedVertex t 2)) *
        f (M.position (M.orderedVertex t 1)) < 0 := by simpa [mul_comm] using h12''
    have h10 : ¬ f (M.position (M.orderedVertex t 1)) *
        f (M.position (M.orderedVertex t 0)) < 0 := by simpa [mul_comm] using h01
    have h20 : ¬ f (M.position (M.orderedVertex t 2)) *
        f (M.position (M.orderedVertex t 0)) < 0 := by simpa [mul_comm] using h02'
    have hz := third_eq_zero_of_one_crossing h12'' h10 h20
    rcases mul_neg_iff.mp h12'' with h | h
    · apply M.edgePattern_monochromatic_positive
      · simpa using h.1.le
      · simpa using h.2.le
      · simpa using hz
      · simpa using M.localCutVertex_apply_eq_zero f t 1 2 h12''
    · apply M.edgePattern_monochromatic_negative
      · simpa using h.1.le
      · simpa using h.2.le
      · simpa using hz
      · simpa using M.localCutVertex_apply_eq_zero f t 1 2 h12''
  · have hsign := same_closed_side_of_pairwise_products
        (not_lt.mp h01) (not_lt.mp h02') (not_lt.mp h12'')
    intro s hs
    simp only [Finset.mem_singleton] at hs
    subst s
    rcases hsign with h | h
    · left
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simpa using h.1
      · simpa using h.2.1
      · simpa using h.2.2
    · right
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simpa using h.1
      · simpa using h.2.1
      · simpa using h.2.2
noncomputable def localMeshTriangles (t : M.Triangle) :
    Finset (Finset (M.RefinedVertex f)) := by
  classical
  exact if hp : Nonempty (M.PositiveStrictOrdering f t) then
    let o := Classical.choice hp
    (M.strictMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.positive o.negative_one o.negative_two).triangles
  else if hn : Nonempty (M.NegativeStrictOrdering f t) then
    let o := Classical.choice hn
    (M.strictNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.negative o.positive_one o.positive_two).triangles
  else if hep : Nonempty (M.PositiveEdgeOrdering f t) then
    let o := Classical.choice hep
    (M.edgeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.positive o.negative).triangles
  else if hen : Nonempty (M.NegativeEdgeOrdering f t) then
    let o := Classical.choice hen
    (M.edgeNegativeMeshFor f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.negative o.positive).triangles
  else
    (M.unchangedMeshFor f (M.orderedVertex t)
      (M.orderedVertex_affineIndependent t)).triangles
theorem card_of_mem_localMeshTriangles (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) : s.card = 3 := by
  classical
  unfold localMeshTriangles at hs
  split_ifs at hs with hp hn hep hen
  · exact (M.strictMeshFor f _ _ _ _ _).card_triangle s hs
  · exact (M.strictNegativeMeshFor f _ _ _ _ _).card_triangle s hs
  · exact (M.edgeMeshFor f _ _ _ _).card_triangle s hs
  · exact (M.edgeNegativeMeshFor f _ _ _ _).card_triangle s hs
  · exact (M.unchangedMeshFor f _ _).card_triangle s hs
theorem affineIndependent_of_mem_localMeshTriangles (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    AffineIndependent ℝ fun v : s => (v.1 : Plane) := by
  classical
  unfold localMeshTriangles at hs
  split_ifs at hs with hp hn hep hen
  · exact (M.strictMeshFor f _ _ _ _ _).affineIndependent_triangle s hs
  · exact (M.strictNegativeMeshFor f _ _ _ _ _).affineIndependent_triangle s hs
  · exact (M.edgeMeshFor f _ _ _ _).affineIndependent_triangle s hs
  · exact (M.edgeNegativeMeshFor f _ _ _ _).affineIndependent_triangle s hs
  · exact (M.unchangedMeshFor f _ _).affineIndependent_triangle s hs
theorem localMeshTriangles_monochromatic (t : M.Triangle) :
    M.RefinedTrianglesMonochromatic f (M.localMeshTriangles f t) := by
  classical
  unfold localMeshTriangles
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    rw [M.strictMeshFor_triangles]
    apply M.strictPattern_monochromatic_positive
    · simpa [o, strictVertices, Function.comp_apply] using o.positive.le
    · simpa [o, strictVertices, Function.comp_apply] using o.negative_one.le
    · simpa [o, strictVertices, Function.comp_apply] using o.negative_two.le
    · rw [M.strictVertices_f]
      simp
    · rw [M.strictVertices_f]
      simp
  · let o := Classical.choice hn
    exact M.strictNegativeMeshFor_monochromatic f _ _
      o.negative o.positive_one o.positive_two
  · let o := Classical.choice hep
    rw [M.edgeMeshFor_triangles]
    apply M.edgePattern_monochromatic_positive
    · simpa [o, edgeVertices, Function.comp_apply] using o.positive.le
    · simpa [o, edgeVertices, Function.comp_apply] using o.negative.le
    · rw [M.edgeVertices_f f _ o.positive o.negative o.zero]
      rfl
    · rw [M.edgeVertices_f f _ o.positive o.negative o.zero]
      rfl
  · let o := Classical.choice hen
    exact M.edgeNegativeMeshFor_monochromatic f _ _ o.negative o.positive o.zero
  · have hpair := pairwise_nonnegative_of_no_orderings M f t hp hn hep hen
    have hsign := same_closed_side_of_pairwise_products hpair.1 hpair.2.1 hpair.2.2
    intro s hs
    unfold unchangedMeshFor at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    have hr : r = Finset.univ := Finset.mem_singleton.mp hr
    subst r
    rcases hsign with h | h
    · left
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      fin_cases i
      · change 0 ≤ f (M.position (M.orderedVertex t 0)); exact h.1
      · change 0 ≤ f (M.position (M.orderedVertex t 1)); exact h.2.1
      · change 0 ≤ f (M.position (M.orderedVertex t 2)); exact h.2.2
    · right
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      fin_cases i
      · change f (M.position (M.orderedVertex t 0)) ≤ 0; exact h.1
      · change f (M.position (M.orderedVertex t 1)) ≤ 0; exact h.2.1
      · change f (M.position (M.orderedVertex t 2)) ≤ 0; exact h.2.2
theorem local_child_vertex_old_or_zero (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {x : M.RefinedVertex f} (hx : x ∈ s) :
    (∃ v ∈ t.1, (x : Plane) = M.position v) ∨ f (x : Plane) = 0 := by
  classical
  unfold localMeshTriangles at hs
  split_ifs at hs with hp hn hep hen
  · let o := Classical.choice hp
    rw [M.strictMeshFor_triangles] at hs
    obtain ⟨i, rfl⟩ := exists_index_of_mem_strictPattern _ hs hx
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      rw [M.strictVertices_f]
      rfl
    · right
      rw [M.strictVertices_f]
      rfl
  · let o := Classical.choice hn
    unfold strictNegativeMeshFor at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.strictMeshFor_triangles] at hr
    obtain ⟨i, rfl⟩ := exists_index_of_mem_strictPattern _ hr hy
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      change f (M.strictVertices (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 3 : Plane) = 0
      have h := M.strictVertices_f (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 3
      simpa using h
    · right
      change f (M.strictVertices (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 4 : Plane) = 0
      have h := M.strictVertices_f (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive_one)
        (by simpa using o.positive_two) 4
      simpa using h
  · let o := Classical.choice hep
    rw [M.edgeMeshFor_triangles] at hs
    obtain ⟨i, rfl⟩ := exists_index_of_mem_edgePattern _ hs hx
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      rw [M.edgeVertices_f f _ o.positive o.negative o.zero]
      rfl
  · let o := Classical.choice hen
    unfold edgeNegativeMeshFor at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.edgeMeshFor_triangles] at hr
    obtain ⟨i, rfl⟩ := exists_index_of_mem_edgePattern _ hr hy
    fin_cases i
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · left; exact ⟨_, M.orderedVertex_mem t _, rfl⟩
    · right
      change f (M.edgeVertices (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive) 3 : Plane) = 0
      have h := M.edgeVertices_f (-f) (M.orderedVertex t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive) (by simpa using o.zero) 3
      simpa using h
  · unfold unchangedMeshFor at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    have hr : r = Finset.univ := Finset.mem_singleton.mp hr
    subst r
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    left
    exact ⟨_, M.orderedVertex_mem t i, rfl⟩
theorem localMeshTriangles_support (t : M.Triangle) :
    (⋃ s ∈ M.localMeshTriangles f t,
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f)))) =
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  classical
  unfold localMeshTriangles
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    dsimp only [Function.comp_apply]
    have h := M.strictMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.positive o.negative_one o.negative_two
    rw [(M.strictMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.positive o.negative_one o.negative_two).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  · let o := Classical.choice hn
    dsimp only [Function.comp_apply]
    have h := M.strictNegativeMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm)
      o.negative o.positive_one o.positive_two
    rw [(M.strictNegativeMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.negative o.positive_one o.positive_two).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  · let o := Classical.choice hep
    dsimp only [Function.comp_apply]
    have h := M.edgeMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.positive o.negative
    rw [(M.edgeMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.positive o.negative).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  · let o := Classical.choice hen
    dsimp only [Function.comp_apply]
    have h := M.edgeNegativeMeshFor_support f (M.orderedVertex t ∘ o.perm)
      (M.orderedVertex_perm_affineIndependent t o.perm) o.negative o.positive
    rw [(M.edgeNegativeMeshFor f (M.orderedVertex t ∘ o.perm) _
      o.negative o.positive).toPlaneComplex_support] at h
    rw [M.range_orderedVertex_perm t o.perm] at h
    exact h
  · simp only [unchangedMeshFor, TriangleMesh.reindex, TriangleMesh.single,
      oldVerticesEmbedding]
    have h := M.unchangedMeshFor_support f (M.orderedVertex t)
      (M.orderedVertex_affineIndependent t)
    rw [(M.unchangedMeshFor f (M.orderedVertex t) _).toPlaneComplex_support] at h
    rw [Set.range_comp, M.range_orderedVertex t] at h
    exact h
theorem localMeshTriangles_inter (t : M.Triangle)
    {s u : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (hu : u ∈ M.localMeshTriangles f t) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (u : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ u : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  unfold localMeshTriangles at hs hu
  split_ifs at hs hu with hp hn hep hen
  · exact (M.strictMeshFor f _ _ _ _ _).triangle_inter s hs u hu
  · exact (M.strictNegativeMeshFor f _ _ _ _ _).triangle_inter s hs u hu
  · exact (M.edgeMeshFor f _ _ _ _).triangle_inter s hs u hu
  · exact (M.edgeNegativeMeshFor f _ _ _ _).triangle_inter s hs u hu
  · exact (M.unchangedMeshFor f _ _).triangle_inter s hs u hu
theorem convexHull_child_subset_parent (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ⊆
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  rw [← M.localMeshTriangles_support f t]
  exact Set.subset_iUnion_of_subset s
    (Set.subset_iUnion_of_subset hs subset_rfl)
theorem child_vertex_mem_parent (t : M.Triangle)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {v : M.RefinedVertex f} (hv : v ∈ s) :
    (v : Plane) ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  apply M.convexHull_child_subset_parent f t hs
  exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
noncomputable def oppositeCoord (t : M.Triangle) (k : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  (affineBasisOfTriangle (M.position ∘ M.orderedVertex t)
    (M.orderedVertex_affineIndependent t)).coord k
@[simp] theorem oppositeCoord_vertex (t : M.Triangle) (k i : Fin 3) :
    M.oppositeCoord t k (M.position (M.orderedVertex t i)) = if k = i then 1 else 0 := by
  exact AffineBasis.coord_apply _ _ _
noncomputable def oppositeEdgePoints (t : M.Triangle) (k : Fin 3) : Finset Plane :=
  (Finset.univ.erase k).image (M.position ∘ M.orderedVertex t)
theorem oppositeEdgePoints_subset_parentPoints (t : M.Triangle) (k : Fin 3) :
    M.oppositeEdgePoints t k ⊆ Finset.univ.image (M.position ∘ M.orderedVertex t) := by
  exact Finset.image_subset_image (Finset.erase_subset _ _)
theorem oppositeCoord_nonneg_of_mem_parent (t : M.Triangle) (k : Fin 3)
    {x : Plane} (hx : x ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex))) :
    0 ≤ M.oppositeCoord t k x := by
  have hrange : Set.range (M.position ∘ M.orderedVertex t) =
      M.position '' (t.1 : Set M.Vertex) := by
    rw [Set.range_comp, M.range_orderedVertex t]
  rw [← hrange] at hx
  apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage (M.oppositeCoord t k)) hx
  rintro x ⟨i, rfl⟩
  change 0 ≤ M.oppositeCoord t k (M.position (M.orderedVertex t i))
  rw [M.oppositeCoord_vertex]
  split_ifs <;> norm_num
theorem parent_inter_oppositeCoord_zero (t : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩
        {x | M.oppositeCoord t k x = 0} =
      convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) := by
  let p : Fin 3 → Plane := M.position ∘ M.orderedVertex t
  have hp : Function.Injective p :=
    M.position_injective.comp (M.orderedVertex_injective t)
  have hrange : M.position '' (t.1 : Set M.Vertex) =
      ((Finset.univ.image p : Finset Plane) : Set Plane) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      M.range_orderedVertex t]
  rw [hrange]
  rw [convexHull_inter_affine_zero_of_nonneg]
  · apply congrArg (convexHull ℝ)
    ext x
    change x ∈ (Finset.univ.image p).filter (fun x ↦ M.oppositeCoord t k x = 0) ↔
      x ∈ M.oppositeEdgePoints t k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      oppositeEdgePoints, Finset.mem_erase]
    constructor
    · rintro ⟨⟨i, hix⟩, hi⟩
      refine ⟨i, ⟨?_, trivial⟩, hix⟩
      intro hki
      subst i
      have hzero : M.oppositeCoord t k (M.position (M.orderedVertex t k)) = 0 := by
        change M.oppositeCoord t k (p k) = 0
        rw [hix]
        exact hi
      rw [M.oppositeCoord_vertex] at hzero
      norm_num at hzero
    · rintro ⟨i, ⟨hik, -⟩, hix⟩
      refine ⟨⟨i, hix⟩, ?_⟩
      rw [← hix]
      change M.oppositeCoord t k (M.position (M.orderedVertex t i)) = 0
      rw [M.oppositeCoord_vertex]
      simp [Ne.symm hik]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ M.oppositeCoord t k (M.position (M.orderedVertex t i))
    rw [M.oppositeCoord_vertex]
    split_ifs <;> norm_num
noncomputable def childEdgeTrace (t : M.Triangle) (k : Fin 3)
    (s : Finset (M.RefinedVertex f)) : Finset (M.RefinedVertex f) :=
  s.filter fun v => M.oppositeCoord t k (v : Plane) = 0
theorem child_inter_oppositeEdge (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (M.childEdgeTrace f t k s : Set (M.RefinedVertex f))) := by
  classical
  let A := convexHull ℝ
    (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f)))
  let P := convexHull ℝ (M.position '' (t.1 : Set M.Vertex))
  let Z : Set Plane := {x | M.oppositeCoord t k x = 0}
  have hAP : A ⊆ P := M.convexHull_child_subset_parent f t hs
  have hedge : P ∩ Z =
      convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) :=
    M.parent_inter_oppositeCoord_zero t k
  rw [← hedge]
  have hinter : A ∩ (P ∩ Z) = A ∩ Z := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, hx.2.2⟩
    · exact fun hx => ⟨hx.1, hAP hx.1, hx.2⟩
  rw [hinter]
  dsimp only [A]
  simp only [← Finset.coe_image]
  rw [convexHull_inter_affine_zero_of_nonneg]
  · apply congrArg (convexHull ℝ)
    ext x
    change x ∈ (s.image ((↑) : M.RefinedVertex f → Plane)).filter
        (fun x ↦ M.oppositeCoord t k x = 0) ↔
      x ∈ (M.childEdgeTrace f t k s).image ((↑) : M.RefinedVertex f → Plane)
    simp only [Finset.mem_filter, Finset.mem_image, childEdgeTrace]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨v, ⟨hv, hz⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv.1, rfl⟩, hv.2⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact M.oppositeCoord_nonneg_of_mem_parent t k
      (M.child_vertex_mem_parent f t hs hv)
theorem exists_oppositeEdgePoints_eq (t : M.Triangle) {e : Finset M.Vertex}
    (het : e ⊆ t.1) (hecard : e.card = 2) :
    ∃ k : Fin 3, M.oppositeEdgePoints t k = e.image M.position := by
  have hne : e ≠ t.1 := by
    intro h
    have hc := hecard
    rw [h, M.card_triangle t.1 t.2] at hc
    omega
  have hss : e ⊂ t.1 := Finset.ssubset_iff_subset_ne.mpr ⟨het, hne⟩
  obtain ⟨w, hwt, hwe⟩ := Finset.exists_of_ssubset hss
  have hwrange : w ∈ Set.range (M.orderedVertex t) := by
    rw [M.range_orderedVertex t]
    exact hwt
  obtain ⟨k, hwk⟩ := hwrange
  have herase : t.1.erase w = e := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      exact Finset.mem_erase.mpr ⟨fun hvw => hwe (hvw ▸ hv), het hv⟩
    · rw [Finset.card_erase_of_mem hwt, M.card_triangle t.1 t.2, hecard]
  refine ⟨k, ?_⟩
  apply Finset.ext
  intro x
  simp only [oppositeEdgePoints, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨i, hik, rfl⟩
    refine ⟨M.orderedVertex t i, ?_, rfl⟩
    rw [← herase]
    exact Finset.mem_erase.mpr ⟨fun hiw => hik (M.orderedVertex_injective t
      (hiw.trans hwk.symm)), M.orderedVertex_mem t i⟩
  · rintro ⟨v, hve, rfl⟩
    have hvt : v ∈ t.1 := het hve
    have hvrange : v ∈ Set.range (M.orderedVertex t) := by
      rw [M.range_orderedVertex t]
      exact hvt
    obtain ⟨i, rfl⟩ := hvrange
    refine ⟨i, ?_, rfl⟩
    intro hik
    subst i
    apply hwe
    simpa [hwk] using hve
theorem affine_apply_injectiveOn_segment {g : Plane →ᵃ[ℝ] ℝ} {p q : Plane}
    (hpq : g p ≠ g q) : Set.InjOn g (segment ℝ p q) := by
  intro x hx y hy hxy
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap] at hxy
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul] at hxy
  have hd : g q - g p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hab : a = b := by
    rcases lt_or_gt_of_ne hd with hdneg | hdpos <;> nlinarith
  rw [hab]
theorem eq_endpoint_of_mem_segment_apply_zero_of_mul_nonneg
    {g : Plane →ᵃ[ℝ] ℝ} {p q x : Plane}
    (hprod : 0 ≤ g p * g q) (hnotboth : ¬ (g p = 0 ∧ g q = 0))
    (hx : x ∈ segment ℝ p q) (hzero : g x = 0) : x = p ∨ x = q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [g.apply_lineMap, AffineMap.lineMap_apply_module] at hzero
  simp only [smul_eq_mul] at hzero
  by_cases hp : g p = 0
  · have hq : g q ≠ 0 := fun hq => hnotboth ⟨hp, hq⟩
    have ht0 : t = 0 := by
      rw [hp] at hzero
      apply (mul_eq_zero.mp (by linarith : t * g q = 0)).resolve_right hq
    left
    simp [ht0, AffineMap.lineMap_apply_module]
  · by_cases hq : g q = 0
    · have ht1 : t = 1 := by
        rw [hq] at hzero
        have : (1 - t) * g p = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hp
        linarith
      right
      simp [ht1, AffineMap.lineMap_apply_module]
    · have hpos : 0 < g p * g q := lt_of_le_of_ne hprod (mul_ne_zero hp hq).symm
      rcases mul_pos_iff.mp hpos with hsign | hsign
      · have ht0 := ht.1
        have ht1 := ht.2
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hsign.1.le,
          mul_nonneg ht0 hsign.2.le]
      · have ht0 := ht.1
        have ht1 := ht.2
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (neg_nonneg.mpr hsign.1.le),
          mul_nonneg ht0 (neg_nonneg.mpr hsign.2.le)]
theorem affineIndependent_subset_pair {p q : Plane} (hpq : p ≠ q)
    {s : Set Plane} (hs : s ⊆ {p, q}) :
    AffineIndependent ℝ ((↑) : s → Plane) := by
  have h := (affineIndependent_of_ne (k := ℝ) hpq).range
  apply h.mono
  simpa [Set.pair_comm] using hs
theorem old_vertex_mem_of_oppositeCoord_zero (t : M.Triangle) (k : Fin 3)
    {e : Finset M.Vertex} (hedge : M.oppositeEdgePoints t k = e.image M.position)
    {v : M.Vertex} (hvt : v ∈ t.1)
    (hzero : M.oppositeCoord t k (M.position v) = 0) : v ∈ e := by
  have hvrange : v ∈ Set.range (M.orderedVertex t) := by
    rw [M.range_orderedVertex t]
    exact hvt
  obtain ⟨i, rfl⟩ := hvrange
  have hik : k ≠ i := by
    intro hki
    subst i
    rw [M.oppositeCoord_vertex] at hzero
    norm_num at hzero
  have hp : M.position (M.orderedVertex t i) ∈ M.oppositeEdgePoints t k := by
    unfold oppositeEdgePoints
    exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩, rfl⟩
  rw [hedge] at hp
  obtain ⟨w, hwe, hw⟩ := Finset.mem_image.mp hp
  exact M.position_injective hw |>.symm ▸ hwe
theorem trace_vertex_old_edge_or_zero (t : M.Triangle) (k : Fin 3)
    {e : Finset M.Vertex} (hedge : M.oppositeEdgePoints t k = e.image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    (∃ v ∈ e, (x : Plane) = M.position v) ∨ f (x : Plane) = 0 := by
  have hxs : x ∈ s := (Finset.mem_filter.mp hx).1
  have hxcoord : M.oppositeCoord t k (x : Plane) = 0 := (Finset.mem_filter.mp hx).2
  rcases M.local_child_vertex_old_or_zero f t hs hxs with hold | hzero
  · obtain ⟨v, hvt, hxv⟩ := hold
    left
    refine ⟨v, M.old_vertex_mem_of_oppositeCoord_zero t k hedge hvt ?_, hxv⟩
    rw [← hxv]
    exact hxcoord
  · exact Or.inr hzero
theorem trace_vertex_mem_oppositeEdgeHull (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    (x : Plane) ∈ convexHull ℝ ((M.oppositeEdgePoints t k : Finset Plane) : Set Plane) := by
  rw [← M.parent_inter_oppositeCoord_zero t k]
  exact ⟨M.child_vertex_mem_parent f t hs (Finset.mem_filter.mp hx).1,
    (Finset.mem_filter.mp hx).2⟩
theorem trace_vertex_eq_endpoint_or_cut (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (hab : a ≠ b)
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (ha : 0 < f (M.position a)) (hb : f (M.position b) < 0)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    x = M.oldRefinedVertex f a ∨ x = M.oldRefinedVertex f b ∨
      x = M.cutRefinedVertex f a b (mul_neg_of_pos_of_neg ha hb) := by
  rcases M.trace_vertex_old_edge_or_zero f t k hedge hs hx with hold | hzero
  · obtain ⟨v, hv, hxv⟩ := hold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (Subtype.ext hxv)
    · exact Or.inr (Or.inl (Subtype.ext hxv))
  · right; right
    apply Subtype.ext
    apply affineCutPoint.eq_of_mem_segment_of_apply_eq_zero f (M.position a) (M.position b)
      ha hb
    · have hxedge := M.trace_vertex_mem_oppositeEdgeHull f t k hs hx
      rw [hedge] at hxedge
      simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_singleton] at hxedge
      rwa [convexHull_pair] at hxedge
    · exact hzero
theorem trace_vertex_eq_endpoint_of_mul_nonneg (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (hab : a ≠ b)
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (hprod : 0 ≤ f (M.position a) * f (M.position b))
    (hnotboth : ¬ (f (M.position a) = 0 ∧ f (M.position b) = 0))
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    x = M.oldRefinedVertex f a ∨ x = M.oldRefinedVertex f b := by
  rcases M.trace_vertex_old_edge_or_zero f t k hedge hs hx with hold | hzero
  · obtain ⟨v, hv, hxv⟩ := hold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (Subtype.ext hxv)
    · exact Or.inr (Subtype.ext hxv)
  · have hxedge := M.trace_vertex_mem_oppositeEdgeHull f t k hs hx
    rw [hedge] at hxedge
    simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] at hxedge
    rw [convexHull_pair] at hxedge
    rcases eq_endpoint_of_mem_segment_apply_zero_of_mul_nonneg hprod hnotboth hxedge hzero
      with hxa | hxb
    · exact Or.inl (Subtype.ext hxa)
    · exact Or.inr (Subtype.ext hxb)
theorem orderedVertex_eq_endpoint_of_ne_opposite (t : M.Triangle) (k j : Fin 3)
    {a b : M.Vertex}
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    (hjk : j ≠ k) : M.orderedVertex t j = a ∨ M.orderedVertex t j = b := by
  have hp : M.position (M.orderedVertex t j) ∈ M.oppositeEdgePoints t k := by
    unfold oppositeEdgePoints
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩, rfl⟩
  rw [hedge] at hp
  obtain ⟨v, hv, hpos⟩ := Finset.mem_image.mp hp
  have hvj : v = M.orderedVertex t j := M.position_injective hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Or.inl hvj.symm
  · exact Or.inr hvj.symm
theorem trace_vertex_eq_endpoint_of_edge_in_line (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (_ : a ≠ b)
    (hedge : M.oppositeEdgePoints t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (ha : f (M.position a) = 0) (hb : f (M.position b) = 0)
    {x : M.RefinedVertex f} (hx : x ∈ M.childEdgeTrace f t k s) :
    x = M.oldRefinedVertex f a ∨ x = M.oldRefinedVertex f b := by
  classical
  have hzero (j : Fin 3) (hjk : j ≠ k) :
      f (M.position (M.orderedVertex t j)) = 0 := by
    rcases M.orderedVertex_eq_endpoint_of_ne_opposite t k j hedge hjk with hj | hj
    · simpa [hj] using ha
    · simpa [hj] using hb
  have hp : ¬ Nonempty (M.PositiveStrictOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.negative_one]
    · linarith [hzero (o.perm 0) h0k, o.positive]
  have hn : ¬ Nonempty (M.NegativeStrictOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.positive_one]
    · linarith [hzero (o.perm 0) h0k, o.negative]
  have hep : ¬ Nonempty (M.PositiveEdgeOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.negative]
    · linarith [hzero (o.perm 0) h0k, o.positive]
  have hen : ¬ Nonempty (M.NegativeEdgeOrdering f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.positive]
    · linarith [hzero (o.perm 0) h0k, o.negative]
  unfold localMeshTriangles at hs
  simp only [hp, hn, hep, hen, ↓reduceDIte] at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr : r = Finset.univ := Finset.mem_singleton.mp hr
  subst r
  have hxs := (Finset.mem_filter.mp hx).1
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hxs
  have hjk : j ≠ k := by
    intro hjk
    subst j
    have hz := (Finset.mem_filter.mp hx).2
    change M.oppositeCoord t k
        (M.oldRefinedVertex f (M.orderedVertex t k) : Plane) = 0 at hz
    change M.oppositeCoord t k (M.position (M.orderedVertex t k)) = 0 at hz
    rw [M.oppositeCoord_vertex] at hz
    norm_num at hz
  rcases M.orderedVertex_eq_endpoint_of_ne_opposite t k j hedge hjk with hj | hj
  · left
    change M.oldRefinedVertex f (M.orderedVertex t j) = M.oldRefinedVertex f a
    rw [hj]
  · right
    change M.oldRefinedVertex f (M.orderedVertex t j) = M.oldRefinedVertex f b
    rw [hj]
theorem childEdgeTrace_monochromatic (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t) :
    (∀ x ∈ M.childEdgeTrace f t k s, 0 ≤ f (x : Plane)) ∨
      (∀ x ∈ M.childEdgeTrace f t k s, f (x : Plane) ≤ 0) := by
  rcases M.localMeshTriangles_monochromatic f t s hs with h | h
  · exact Or.inl fun x hx => h x (Finset.mem_filter.mp hx).1
  · exact Or.inr fun x hx => h x (Finset.mem_filter.mp hx).1
private theorem convexHull_inter_of_opposite_three_point_subsets
    {a b z : M.RefinedVertex f}
    (ha : 0 < f (a : Plane)) (hb : f (b : Plane) < 0) (hz : f (z : Plane) = 0)
    {C D : Finset (M.RefinedVertex f)}
    (hCclass : ∀ x ∈ C, x = a ∨ x = b ∨ x = z)
    (hDclass : ∀ x ∈ D, x = a ∨ x = b ∨ x = z)
    (hC : ∀ x ∈ C, 0 ≤ f (x : Plane)) (hD : ∀ x ∈ D, f (x : Plane) ≤ 0) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (C : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (D : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((C ∩ D : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let val : M.RefinedVertex f → Plane := (↑)
  simp only [← Finset.coe_image]
  have hCsub : C ⊆ {a, z} := by
    intro x hx
    rcases hCclass x hx with rfl | rfl | rfl
    · simp
    · exfalso; linarith [hC _ hx]
    · simp
  have hDsub : D ⊆ {b, z} := by
    intro x hx
    rcases hDclass x hx with rfl | rfl | rfl
    · exfalso; linarith [hD _ hx]
    · simp
    · simp
  by_cases hzC : z ∈ C
  · by_cases hzD : z ∈ D
    · have hCzero : (C.image val).filter (fun p ↦ f p = 0) = {(z : Plane)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hxzero⟩
          rcases hCclass x hx with rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        · rintro rfl
          exact ⟨⟨z, hzC, rfl⟩, hz⟩
      have hDzero : (D.image val).filter (fun p ↦ f p = 0) = {(z : Plane)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hxzero⟩
          rcases hDclass x hx with rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        · rintro rfl
          exact ⟨⟨z, hzD, rfl⟩, hz⟩
      have hinter := convexHull_inter_of_affine_separation
        (C.image val) (D.image val) ({(z : Plane)} : Finset Plane) f
        (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact hC x hx)
        (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact hD x hx)
        hCzero hDzero
      have hCD : C ∩ D = {z} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxC, hxD⟩
          have hxpair := hCsub hxC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
          rcases hxpair with hxa | hxz
          · subst x
            exfalso
            linarith [hD a hxD]
          · exact hxz
        · rintro rfl
          exact ⟨hzC, hzD⟩
      rw [hCD]
      simpa [val] using hinter
    · have hDsingle : D ⊆ {b} := by
        intro x hx
        have hxpair := hDsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
        rcases hxpair with hxb | hxz
        · simp [hxb]
        · exact False.elim (hzD (hxz ▸ hx))
      have hDgeom : convexHull ℝ ((D.image val : Finset Plane) : Set Plane) ⊆ {(b : Plane)} :=
        convexHull_min (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          simpa [val] using hDsingle hx) (convex_singleton _)
      have hCnonneg : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ⊆
          {p | 0 ≤ f p} := convexHull_min (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hC x hx) ((convex_Ici (0 : ℝ)).affine_preimage f)
      have hleft : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
          convexHull ℝ ((D.image val : Finset Plane) : Set Plane) = ∅ := by
        apply Set.Subset.antisymm
        · intro p hp
          have hpb := hDgeom hp.2
          simp only [Set.mem_singleton_iff] at hpb
          subst p
          exfalso
          have hbnonneg : 0 ≤ f (b : Plane) := hCnonneg hp.1
          linarith
        · exact Set.empty_subset _
      have hCD : C ∩ D = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' := Finset.mem_inter.mp hx
          have hxb := hDsingle hx'.2
          simp only [Finset.mem_singleton] at hxb
          subst x
          exfalso
          linarith [hC b hx'.1]
        · intro hx
          simp at hx
      rw [hleft, hCD]
      simp
  · have hCsingle : C ⊆ {a} := by
      intro x hx
      have hxpair := hCsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
      rcases hxpair with hxa | hxz
      · simp [hxa]
      · exact False.elim (hzC (hxz ▸ hx))
    have hCgeom : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ⊆ {(a : Plane)} :=
      convexHull_min (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        simpa [val] using hCsingle hx) (convex_singleton _)
    have hDnonpos : convexHull ℝ ((D.image val : Finset Plane) : Set Plane) ⊆
        {p | f p ≤ 0} := convexHull_min (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hD x hx) ((convex_Iic (0 : ℝ)).affine_preimage f)
    have hleft : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
        convexHull ℝ ((D.image val : Finset Plane) : Set Plane) = ∅ := by
      apply Set.Subset.antisymm
      · intro p hp
        have hpa := hCgeom hp.1
        simp only [Set.mem_singleton_iff] at hpa
        subst p
        exfalso
        have hanonpos : f (a : Plane) ≤ 0 := hDnonpos hp.2
        linarith
      · exact Set.empty_subset _
    have hCD : C ∩ D = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_inter.mp hx
        have hxa := hCsingle hx'.1
        simp only [Finset.mem_singleton] at hxa
        subst x
        exfalso
        linarith [hD a hx'.2]
      · intro hx
        simp at hx
    rw [hleft, hCD]
    simp
theorem convexHull_inter_of_signed_three_point_subsets
    {a b z : M.RefinedVertex f}
    (ha : 0 < f (a : Plane)) (hb : f (b : Plane) < 0) (hz : f (z : Plane) = 0)
    {A B : Finset (M.RefinedVertex f)}
    (hAclass : ∀ x ∈ A, x = a ∨ x = b ∨ x = z)
    (hBclass : ∀ x ∈ B, x = a ∨ x = b ∨ x = z)
    (hAmono : (∀ x ∈ A, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ A, f (x : Plane) ≤ 0))
    (hBmono : (∀ x ∈ B, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ B, f (x : Plane) ≤ 0)) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (A : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (B : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((A ∩ B : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let val : M.RefinedVertex f → Plane := (↑)
  let AP : Finset Plane := A.image val
  let BP : Finset Plane := B.image val
  have ha_ne_z : (a : Plane) ≠ (z : Plane) := by
    intro h
    have := congrArg f h
    linarith
  have hb_ne_z : (b : Plane) ≠ (z : Plane) := by
    intro h
    have := congrArg f h
    linarith
  have sameSide
      (hA : ∀ x ∈ A, 0 ≤ f (x : Plane))
      (hB : ∀ x ∈ B, 0 ≤ f (x : Plane)) :
      convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
        convexHull ℝ ((AP ∩ BP : Finset Plane) : Set Plane) := by
    have hAsub : A ⊆ {a, z} := by
      intro x hx
      rcases hAclass x hx with rfl | rfl | rfl
      · simp
      · exfalso; linarith [hA _ hx]
      · simp
    have hBsub : B ⊆ {a, z} := by
      intro x hx
      rcases hBclass x hx with rfl | rfl | rfl
      · simp
      · exfalso; linarith [hB _ hx]
      · simp
    have hPsub : (AP ∪ BP : Finset Plane) ⊆ {(a : Plane), (z : Plane)} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hAsub hv
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hBsub hv
    have hAI : AffineIndependent ℝ
        ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
      apply affineIndependent_subset_pair ha_ne_z
      intro x hx
      change x = (a : Plane) ∨ x = (z : Plane)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hPsub hx
    simpa only [Finset.coe_inter] using (hAI.convexHull_inter').symm
  have sameSideNeg
      (hA : ∀ x ∈ A, f (x : Plane) ≤ 0)
      (hB : ∀ x ∈ B, f (x : Plane) ≤ 0) :
      convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
        convexHull ℝ ((AP ∩ BP : Finset Plane) : Set Plane) := by
    have hAsub : A ⊆ {b, z} := by
      intro x hx
      rcases hAclass x hx with rfl | rfl | rfl
      · exfalso; linarith [hA _ hx]
      · simp
      · simp
    have hBsub : B ⊆ {b, z} := by
      intro x hx
      rcases hBclass x hx with rfl | rfl | rfl
      · exfalso; linarith [hB _ hx]
      · simp
      · simp
    have hPsub : (AP ∪ BP : Finset Plane) ⊆ {(b : Plane), (z : Plane)} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hAsub hv
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hBsub hv
    have hAI : AffineIndependent ℝ
        ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
      apply affineIndependent_subset_pair hb_ne_z
      intro x hx
      change x = (b : Plane) ∨ x = (z : Plane)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hPsub hx
    simpa only [Finset.coe_inter] using (hAI.convexHull_inter').symm
  have oppositeSide {C D : Finset (M.RefinedVertex f)}
      (hCclass : ∀ x ∈ C, x = a ∨ x = b ∨ x = z)
      (hDclass : ∀ x ∈ D, x = a ∨ x = b ∨ x = z)
      (hC : ∀ x ∈ C, 0 ≤ f (x : Plane))
      (hD : ∀ x ∈ D, f (x : Plane) ≤ 0) :
      convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
          convexHull ℝ ((D.image val : Finset Plane) : Set Plane) =
        convexHull ℝ (((C ∩ D).image val : Finset Plane) : Set Plane) := by
    simpa only [← Finset.coe_image] using
      convexHull_inter_of_opposite_three_point_subsets (M := M) (f := f)
        ha hb hz hCclass hDclass hC hD
  simp only [← Finset.coe_image]
  change convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
    convexHull ℝ (((A ∩ B).image val : Finset Plane) : Set Plane)
  have himageInter : (A ∩ B).image val = AP ∩ BP := by
    exact Finset.image_inter _ _ Subtype.val_injective
  rcases hAmono with hA | hA <;> rcases hBmono with hB | hB
  · exact (sameSide hA hB).trans (congrArg (fun S : Set Plane => convexHull ℝ S)
      (by simpa only [Finset.coe_inj] using himageInter.symm))
  · exact oppositeSide hAclass hBclass hA hB
  · rw [Set.inter_comm, Finset.inter_comm]
    exact oppositeSide hBclass hAclass hB hA
  · exact (sameSideNeg hA hB).trans (congrArg (fun S : Set Plane => convexHull ℝ S)
      (by simpa only [Finset.coe_inj] using himageInter.symm))
theorem convexHull_inter_of_two_point_subsets
    {a b : M.RefinedVertex f} (hab : (a : Plane) ≠ (b : Plane))
    {A B : Finset (M.RefinedVertex f)}
    (hA : ∀ x ∈ A, x = a ∨ x = b) (hB : ∀ x ∈ B, x = a ∨ x = b) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (A : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (B : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((A ∩ B : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let AP := A.image ((↑) : M.RefinedVertex f → Plane)
  let BP := B.image ((↑) : M.RefinedVertex f → Plane)
  have hsub : (AP ∪ BP : Finset Plane) ⊆ {(a : Plane), (b : Plane)} := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simpa using hA x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simpa using hB x hx
  have hAI : AffineIndependent ℝ ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
    apply affineIndependent_subset_pair hab
    intro p hp
    change p = (a : Plane) ∨ p = (b : Plane)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hp
  have hinter := (hAI.convexHull_inter').symm
  simp only [← Finset.coe_image]
  have hi : (A ∩ B).image ((↑) : M.RefinedVertex f → Plane) = AP ∩ BP :=
    Finset.image_inter _ _ Subtype.val_injective
  exact hinter.trans (congrArg (fun S : Set Plane => convexHull ℝ S)
    (by simpa only [Finset.coe_inter] using
      congrArg ((↑) : Finset Plane → Set Plane) hi.symm))
def TransverseToEdges : Prop :=
  ∀ (t : M.Triangle) (i j : Fin 3), i ≠ j →
    ¬ (f (M.position (M.orderedVertex t i)) = 0 ∧
      f (M.position (M.orderedVertex t j)) = 0)
theorem lineRefinementTriangles_inter_of_parent_inter_card_two
    (T U : M.Triangle)
    (hcard : (T.1 ∩ U.1).card = 2)
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f T)
    (hq : q ∈ M.localMeshTriangles f U) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  let e : Finset M.Vertex := T.1 ∩ U.1
  have heT : e ⊆ T.1 := Finset.inter_subset_left
  have heU : e ⊆ U.1 := Finset.inter_subset_right
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
  have he' : e = {a, b} := he
  obtain ⟨kT, hkT⟩ := M.exists_oppositeEdgePoints_eq T heT hcard
  obtain ⟨kU, hkU⟩ := M.exists_oppositeEdgePoints_eq U heU hcard
  have hkT' : M.oppositeEdgePoints T kT = ({a, b} : Finset M.Vertex).image M.position := by
    rw [hkT, ← he']
  have hkU' : M.oppositeEdgePoints U kU = ({a, b} : Finset M.Vertex).image M.position := by
    rw [hkU, ← he']
  let A := M.childEdgeTrace f T kT s
  let B := M.childEdgeTrace f U kU q
  let S := convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
    (s : Set (M.RefinedVertex f)))
  let Q := convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
    (q : Set (M.RefinedVertex f)))
  let PT := convexHull ℝ (M.position '' (T.1 : Set M.Vertex))
  let PU := convexHull ℝ (M.position '' (U.1 : Set M.Vertex))
  let F := convexHull ℝ (M.position '' (e : Set M.Vertex))
  have hparent : PT ∩ PU = F := M.triangle_inter T.1 T.2 U.1 U.2
  have hSsub : S ⊆ PT := M.convexHull_child_subset_parent f T hs
  have hQsub : Q ⊆ PU := M.convexHull_child_subset_parent f U hq
  have hrestrict : S ∩ Q = (S ∩ F) ∩ (Q ∩ F) := by
    ext x
    constructor
    · intro hx
      have hxF : x ∈ F := by
        rw [← hparent]
        exact ⟨hSsub hx.1, hQsub hx.2⟩
      exact ⟨⟨hx.1, hxF⟩, hx.2, hxF⟩
    · intro hx
      exact ⟨hx.1.1, hx.2.1⟩
  have hTF : convexHull ℝ ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) = F := by
    dsimp only [F]
    rw [hkT]
    simp only [Finset.coe_image]
  have hUF : convexHull ℝ ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) = F := by
    dsimp only [F]
    rw [hkU]
    simp only [Finset.coe_image]
  have hST := M.child_inter_oppositeEdge f T kT hs
  have hQU := M.child_inter_oppositeEdge f U kU hq
  rw [hTF] at hST
  rw [hUF] at hQU
  have htraceInter : s ∩ q = A ∩ B := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · intro hx
      have hxparent : (x : Plane) ∈ PT ∩ PU :=
        ⟨M.child_vertex_mem_parent f T hs hx.1,
          M.child_vertex_mem_parent f U hq hx.2⟩
      rw [hparent] at hxparent
      have hxTzero : M.oppositeCoord T kT (x : Plane) = 0 := by
        have hxedge : (x : Plane) ∈
            convexHull ℝ ((M.oppositeEdgePoints T kT : Finset Plane) : Set Plane) := by
          rw [hTF]
          exact hxparent
        rw [← M.parent_inter_oppositeCoord_zero T kT] at hxedge
        exact hxedge.2
      have hxUzero : M.oppositeCoord U kU (x : Plane) = 0 := by
        have hxedge : (x : Plane) ∈
            convexHull ℝ ((M.oppositeEdgePoints U kU : Finset Plane) : Set Plane) := by
          rw [hUF]
          exact hxparent
        rw [← M.parent_inter_oppositeCoord_zero U kU] at hxedge
        exact hxedge.2
      exact ⟨Finset.mem_filter.mpr ⟨hx.1, hxTzero⟩,
        Finset.mem_filter.mpr ⟨hx.2, hxUzero⟩⟩
    · intro hx
      exact ⟨(Finset.mem_filter.mp hx.1).1, (Finset.mem_filter.mp hx.2).1⟩
  have hAB :
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (A : Set (M.RefinedVertex f))) ∩
          convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (B : Set (M.RefinedVertex f))) =
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
          ((A ∩ B : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
    by_cases hcross : f (M.position a) * f (M.position b) < 0
    · rcases mul_neg_iff.mp hcross with hsign | hsign
      · let z := M.cutRefinedVertex f a b hcross
        apply M.convexHull_inter_of_signed_three_point_subsets f
          (a := M.oldRefinedVertex f a) (b := M.oldRefinedVertex f b) (z := z)
          hsign.1 hsign.2
          (by simpa [z] using M.pairCutPosition_apply_eq_zero f a b hcross)
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f T kT hab hkT' hs hsign.1 hsign.2 hx
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f U kU hab hkU' hq hsign.1 hsign.2 hx
        · exact M.childEdgeTrace_monochromatic f T kT hs
        · exact M.childEdgeTrace_monochromatic f U kU hq
      · have hcross' : f (M.position b) * f (M.position a) < 0 := by
          simpa [mul_comm] using hcross
        let z := M.cutRefinedVertex f b a hcross'
        apply M.convexHull_inter_of_signed_three_point_subsets f
          (a := M.oldRefinedVertex f b) (b := M.oldRefinedVertex f a) (z := z)
          hsign.2 hsign.1
          (by simpa [z] using M.pairCutPosition_apply_eq_zero f b a hcross')
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f T kT hab.symm
            (by simpa [Finset.pair_comm] using hkT') hs hsign.2 hsign.1 hx
        · intro x hx
          exact M.trace_vertex_eq_endpoint_or_cut f U kU hab.symm
            (by simpa [Finset.pair_comm] using hkU') hq hsign.2 hsign.1 hx
        · exact M.childEdgeTrace_monochromatic f T kT hs
        · exact M.childEdgeTrace_monochromatic f U kU hq
    · apply M.convexHull_inter_of_two_point_subsets f
          (a := M.oldRefinedVertex f a) (b := M.oldRefinedVertex f b)
          (fun h => hab (M.position_injective h))
      · intro x hx
        by_cases hboth : f (M.position a) = 0 ∧ f (M.position b) = 0
        · exact M.trace_vertex_eq_endpoint_of_edge_in_line f T kT hab hkT' hs
            hboth.1 hboth.2 hx
        · exact M.trace_vertex_eq_endpoint_of_mul_nonneg f T kT hab hkT' hs
            (not_lt.mp hcross) hboth hx
      · intro x hx
        by_cases hboth : f (M.position a) = 0 ∧ f (M.position b) = 0
        · exact M.trace_vertex_eq_endpoint_of_edge_in_line f U kU hab hkU' hq
            hboth.1 hboth.2 hx
        · exact M.trace_vertex_eq_endpoint_of_mul_nonneg f U kU hab hkU' hq
            (not_lt.mp hcross) hboth hx
  rw [hrestrict, hST, hQU, hAB, ← htraceInter]
noncomputable def vertexSupportCoord (t : M.Triangle) (i : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Plane 1 - M.oppositeCoord t i
@[simp] theorem vertexSupportCoord_vertex (t : M.Triangle) (i j : Fin 3) :
    M.vertexSupportCoord t i (M.position (M.orderedVertex t j)) =
      if i = j then 0 else 1 := by
  change 1 - M.oppositeCoord t i (M.position (M.orderedVertex t j)) = _
  rw [M.oppositeCoord_vertex]
  split_ifs <;> ring
theorem vertexSupportCoord_nonneg_of_mem_parent (t : M.Triangle) (i : Fin 3)
    {x : Plane} (hx : x ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex))) :
    0 ≤ M.vertexSupportCoord t i x := by
  have hrange : Set.range (M.position ∘ M.orderedVertex t) =
      M.position '' (t.1 : Set M.Vertex) := by
    rw [Set.range_comp, M.range_orderedVertex t]
  rw [← hrange] at hx
  apply convexHull_min ?_
    ((convex_Ici (0 : ℝ)).affine_preimage (M.vertexSupportCoord t i)) hx
  rintro x ⟨j, rfl⟩
  change 0 ≤ M.vertexSupportCoord t i (M.position (M.orderedVertex t j))
  rw [M.vertexSupportCoord_vertex]
  split_ifs <;> norm_num
theorem parent_inter_vertexSupportCoord_zero (t : M.Triangle) (i : Fin 3) :
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩
        {x | M.vertexSupportCoord t i x = 0} =
      {M.position (M.orderedVertex t i)} := by
  let p : Fin 3 → Plane := M.position ∘ M.orderedVertex t
  have hrange : M.position '' (t.1 : Set M.Vertex) =
      ((Finset.univ.image p : Finset Plane) : Set Plane) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      M.range_orderedVertex t]
  rw [hrange]
  rw [convexHull_inter_affine_zero_of_nonneg]
  · have hfilter : (Finset.univ.image p).filter
        (fun x => M.vertexSupportCoord t i x = 0) = {p i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj⟩, hzero⟩
        have hij : i = j := by
          by_contra hij
          have : M.vertexSupportCoord t i (p j) = 1 := by
            change M.vertexSupportCoord t i (M.position (M.orderedVertex t j)) = 1
            rw [M.vertexSupportCoord_vertex, if_neg hij]
          have hzero' : M.vertexSupportCoord t i (p j) = 0 := by
            rw [hj]
            exact hzero
          rw [this] at hzero'
          norm_num at hzero'
        subst j
        exact hj.symm
      · rintro rfl
        refine ⟨⟨i, rfl⟩, ?_⟩
        change M.vertexSupportCoord t i (M.position (M.orderedVertex t i)) = 0
        simp
    rw [hfilter, Finset.coe_singleton, convexHull_singleton]
    simp [p]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ M.vertexSupportCoord t i (M.position (M.orderedVertex t j))
    rw [M.vertexSupportCoord_vertex]
    split_ifs <;> norm_num
theorem old_vertex_mem_child_of_position_mem (t : M.Triangle) (i : Fin 3)
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f t)
    (hmem : M.position (M.orderedVertex t i) ∈
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (s : Set (M.RefinedVertex f)))) :
    M.oldRefinedVertex f (M.orderedVertex t i) ∈ s := by
  classical
  let g := M.vertexSupportCoord t i
  let points : Finset Plane := s.image ((↑) : M.RefinedVertex f → Plane)
  have hg : ∀ x ∈ points, 0 ≤ g x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact M.vertexSupportCoord_nonneg_of_mem_parent t i
      (M.child_vertex_mem_parent f t hs hv)
  have hinter := convexHull_inter_affine_zero_of_nonneg points g hg
  have hcorner : M.position (M.orderedVertex t i) ∈
      convexHull ℝ (points.filter (fun x => g x = 0) : Set Plane) := by
    rw [← hinter]
    refine ⟨?_, ?_⟩
    · simpa [points, Finset.coe_image] using hmem
    · change M.vertexSupportCoord t i (M.position (M.orderedVertex t i)) = 0
      simp
  have hne : (points.filter fun x => g x = 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hcorner
    simp at hcorner
  obtain ⟨p, hp⟩ := hne
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hp'.1
  have hvparent := M.child_vertex_mem_parent f t hs hv
  have hvcorner : (v : Plane) = M.position (M.orderedVertex t i) := by
    have : (v : Plane) ∈
        convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩ {x | g x = 0} := by
      refine ⟨hvparent, ?_⟩
      change g (v : Plane) = 0
      have hpzero := hp'.2
      rw [← hvp] at hpzero
      exact hpzero
    rw [show g = M.vertexSupportCoord t i by rfl,
      M.parent_inter_vertexSupportCoord_zero t i] at this
    simpa using this
  have hvEq : v = M.oldRefinedVertex f (M.orderedVertex t i) := Subtype.ext hvcorner
  rwa [← hvEq]
theorem lineRefinementTriangles_inter_of_parent_inter_card_zero
    (T U : M.Triangle) (hcard : (T.1 ∩ U.1).card = 0)
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f T)
    (hq : q ∈ M.localMeshTriangles f U) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  have he : T.1 ∩ U.1 = ∅ := Finset.card_eq_zero.mp hcard
  have hparents := M.triangle_inter T.1 T.2 U.1 U.2
  rw [he] at hparents
  have hinter : convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (s : Set (M.RefinedVertex f))) ∩
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        (q : Set (M.RefinedVertex f))) = ∅ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxparent : x ∈ convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
          convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
        ⟨M.convexHull_child_subset_parent f T hs hx.1,
          M.convexHull_child_subset_parent f U hq hx.2⟩
      rw [hparents] at hxparent
      simp at hxparent
    · exact Set.empty_subset _
  have hsq : s ∩ q = ∅ := by
    ext v
    constructor
    · intro hv
      have hv' := Finset.mem_inter.mp hv
      have hvparent : (v : Plane) ∈
          convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
            convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
        ⟨M.child_vertex_mem_parent f T hs hv'.1,
          M.child_vertex_mem_parent f U hq hv'.2⟩
      rw [hparents] at hvparent
      simp at hvparent
    · intro hv
      simp at hv
  rw [hinter, hsq]
  simp
theorem lineRefinementTriangles_inter_of_parent_inter_card_one
    (T U : M.Triangle) (hcard : (T.1 ∩ U.1).card = 1)
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.localMeshTriangles f T)
    (hq : q ∈ M.localMeshTriangles f U) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  classical
  obtain ⟨a, hea⟩ := Finset.card_eq_one.mp hcard
  have haT : a ∈ T.1 := Finset.mem_of_mem_inter_left (by rw [hea]; simp)
  have haU : a ∈ U.1 := Finset.mem_of_mem_inter_right (by rw [hea]; simp)
  have harangeT : a ∈ Set.range (M.orderedVertex T) := by
    rw [M.range_orderedVertex T]
    exact haT
  have harangeU : a ∈ Set.range (M.orderedVertex U) := by
    rw [M.range_orderedVertex U]
    exact haU
  obtain ⟨iT, hiT⟩ := harangeT
  obtain ⟨iU, hiU⟩ := harangeU
  have hparents := M.triangle_inter T.1 T.2 U.1 U.2
  rw [hea] at hparents
  simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hparents
  apply Set.Subset.antisymm
  · intro x hx
    have hxparent : x ∈ convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
        convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
      ⟨M.convexHull_child_subset_parent f T hs hx.1,
        M.convexHull_child_subset_parent f U hq hx.2⟩
    rw [hparents] at hxparent
    have hxa : x = M.position a := by simpa using hxparent
    have haS : M.oldRefinedVertex f a ∈ s := by
      rw [← hiT]
      apply M.old_vertex_mem_child_of_position_mem f T iT hs
      simpa [hiT, hxa] using hx.1
    have haQ : M.oldRefinedVertex f a ∈ q := by
      rw [← hiU]
      apply M.old_vertex_mem_child_of_position_mem f U iU hq
      simpa [hiU, hxa] using hx.2
    apply subset_convexHull ℝ
    exact ⟨M.oldRefinedVertex f a, Finset.mem_inter.mpr ⟨haS, haQ⟩,
      by simpa using hxa.symm⟩
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
      convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩
noncomputable def lineRefinementTriangles : Finset (Finset (M.RefinedVertex f)) :=
  Finset.univ.biUnion fun t : M.Triangle => M.localMeshTriangles f t
theorem mem_lineRefinementTriangles_iff {s : Finset (M.RefinedVertex f)} :
    s ∈ M.lineRefinementTriangles f ↔
      ∃ t : M.Triangle, s ∈ M.localMeshTriangles f t := by
  constructor
  · intro hs
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.mp hs
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
theorem card_of_mem_lineRefinementTriangles {s : Finset (M.RefinedVertex f)}
    (hs : s ∈ M.lineRefinementTriangles f) : s.card = 3 := by
  obtain ⟨t, ht⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  exact M.card_of_mem_localMeshTriangles f t ht
theorem affineIndependent_of_mem_lineRefinementTriangles
    {s : Finset (M.RefinedVertex f)} (hs : s ∈ M.lineRefinementTriangles f) :
    AffineIndependent ℝ fun v : s => (v.1 : Plane) := by
  obtain ⟨t, ht⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  exact M.affineIndependent_of_mem_localMeshTriangles f t ht
theorem lineRefinementTriangles_support :
    (⋃ s ∈ M.lineRefinementTriangles f,
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f)))) =
      M.toPlaneComplex.support := by
  rw [M.toPlaneComplex_support]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨t, hst⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
    refine ⟨t.1, t.2, ?_⟩
    rw [← M.localMeshTriangles_support f t]
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hst, hxs⟩⟩
  · rintro ⟨t, ht, hxt⟩
    let T : M.Triangle := ⟨t, ht⟩
    rw [← M.localMeshTriangles_support f T] at hxt
    obtain ⟨s, hxt⟩ := Set.mem_iUnion.mp hxt
    obtain ⟨hs, hxs⟩ := Set.mem_iUnion.mp hxt
    exact ⟨s, M.mem_lineRefinementTriangles_iff f |>.mpr ⟨T, hs⟩, hxs⟩
theorem lineRefinementTriangles_inter
    {s q : Finset (M.RefinedVertex f)} (hs : s ∈ M.lineRefinementTriangles f)
    (hq : q ∈ M.lineRefinementTriangles f) :
    convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (s : Set (M.RefinedVertex f))) ∩
        convexHull ℝ (((↑) : M.RefinedVertex f → Plane) '' (q : Set (M.RefinedVertex f))) =
      convexHull ℝ (((↑) : M.RefinedVertex f → Plane) ''
        ((s ∩ q : Finset (M.RefinedVertex f)) : Set (M.RefinedVertex f))) := by
  obtain ⟨T, hsT⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  obtain ⟨U, hqU⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hq
  by_cases hTU : T = U
  · subst U
    exact M.localMeshTriangles_inter f T hsT hqU
  · have hle : (T.1 ∩ U.1).card ≤ 3 := by
      calc
        (T.1 ∩ U.1).card ≤ T.1.card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := M.card_triangle T.1 T.2
    have hne3 : (T.1 ∩ U.1).card ≠ 3 := by
      intro hc
      have hT : T.1 ∩ U.1 = T.1 := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left (by rw [M.card_triangle T.1 T.2, hc])
      have hU : T.1 ∩ U.1 = U.1 := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (by rw [M.card_triangle U.1 U.2, hc])
      apply hTU
      apply Subtype.ext
      exact hT.symm.trans hU
    have hcases : (T.1 ∩ U.1).card = 0 ∨ (T.1 ∩ U.1).card = 1 ∨
        (T.1 ∩ U.1).card = 2 := by omega
    rcases hcases with hc | hc | hc
    · exact M.lineRefinementTriangles_inter_of_parent_inter_card_zero f T U hc hsT hqU
    · exact M.lineRefinementTriangles_inter_of_parent_inter_card_one f T U hc hsT hqU
    · exact M.lineRefinementTriangles_inter_of_parent_inter_card_two f T U hc hsT hqU
noncomputable def lineRefinementMesh : TriangleMesh where
  Vertex := M.RefinedVertex f
  position := (↑)
  position_injective := Subtype.val_injective
  triangles := M.lineRefinementTriangles f
  card_triangle := fun _ hs => M.card_of_mem_lineRefinementTriangles f hs
  affineIndependent_triangle := fun _ hs =>
    M.affineIndependent_of_mem_lineRefinementTriangles f hs
  triangle_inter := fun _ hs _ hq => M.lineRefinementTriangles_inter f hs hq
theorem lineRefinementMesh_support :
    (M.lineRefinementMesh f).toPlaneComplex.support = M.toPlaneComplex.support := by
  rw [TriangleMesh.toPlaneComplex_support]
  exact M.lineRefinementTriangles_support f
theorem lineRefinementMesh_subdivides :
    (M.lineRefinementMesh f).toPlaneComplex.Subdivides M.toPlaneComplex := by
  constructor
  · exact M.lineRefinementMesh_support f
  · intro s hs
    obtain ⟨-, u, hu, hsu⟩ :=
      (M.lineRefinementMesh f).mem_faces_iff.mp hs
    obtain ⟨t, hut⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hu
    refine ⟨t.1, M.mem_faces_iff.mpr ⟨?_, t.1, t.2, subset_rfl⟩, ?_⟩
    · exact Finset.card_pos.mp (by rw [M.card_triangle t.1 t.2]; omega)
    · exact (convexHull_mono (Set.image_mono hsu)).trans
        (M.convexHull_child_subset_parent f t hut)
theorem lineRefinementMesh_isMonochromatic :
    (M.lineRefinementMesh f).IsMonochromatic f := by
  intro s hs
  obtain ⟨t, hst⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  exact M.localMeshTriangles_monochromatic f t s hst
theorem lineRefinementMesh_preserves_monochromatic (g : Plane →ᵃ[ℝ] ℝ)
    (hM : M.IsMonochromatic g) : (M.lineRefinementMesh f).IsMonochromatic g := by
  intro s hs
  obtain ⟨t, hst⟩ := M.mem_lineRefinementTriangles_iff f |>.mp hs
  rcases hM t.1 t.2 with ht | ht
  · left
    intro v hv
    have hvparent := M.child_vertex_mem_parent f t hst hv
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g) hvparent
    rintro x ⟨w, hw, rfl⟩
    exact ht w hw
  · right
    intro v hv
    have hvparent := M.child_vertex_mem_parent f t hst hv
    apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage g) hvparent
    rintro x ⟨w, hw, rfl⟩
    exact ht w hw
noncomputable def refineByLines : TriangleMesh → List (Plane →ᵃ[ℝ] ℝ) → TriangleMesh
  | M, [] => M
  | M, g :: gs => refineByLines (M.lineRefinementMesh g) gs
theorem refineByLines_support (lines : List (Plane →ᵃ[ℝ] ℝ)) :
    (M.refineByLines lines).toPlaneComplex.support = M.toPlaneComplex.support := by
  induction lines generalizing M with
  | nil => rfl
  | cons g gs ih =>
      rw [refineByLines, ih, lineRefinementMesh_support]
theorem refineByLines_subdivides (lines : List (Plane →ᵃ[ℝ] ℝ)) :
    (M.refineByLines lines).toPlaneComplex.Subdivides M.toPlaneComplex := by
  induction lines generalizing M with
  | nil => exact PlaneComplex.Subdivides.refl M.toPlaneComplex
  | cons g gs ih =>
      change (M.lineRefinementMesh g).refineByLines gs |>.toPlaneComplex |>.Subdivides
        M.toPlaneComplex
      exact (ih (M := M.lineRefinementMesh g)).trans (M.lineRefinementMesh_subdivides g)
theorem refineByLines_preserves_monochromatic
    (lines : List (Plane →ᵃ[ℝ] ℝ)) (g : Plane →ᵃ[ℝ] ℝ)
    (hM : M.IsMonochromatic g) : (M.refineByLines lines).IsMonochromatic g := by
  induction lines generalizing M with
  | nil => exact hM
  | cons f fs ih =>
      exact ih (M := M.lineRefinementMesh f)
        (M.lineRefinementMesh_preserves_monochromatic f g hM)
theorem refineByLines_isMonochromatic_of_mem
    (lines : List (Plane →ᵃ[ℝ] ℝ)) {g : Plane →ᵃ[ℝ] ℝ} (hg : g ∈ lines) :
    (M.refineByLines lines).IsMonochromatic g := by
  induction lines generalizing M with
  | nil => simp at hg
  | cons h hs ih =>
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact (M.lineRefinementMesh g).refineByLines_preserves_monochromatic hs g
          (M.lineRefinementMesh_isMonochromatic g)
      · exact ih (M := M.lineRefinementMesh h) hg
end TriangleMesh
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
def JoinedByBrokenLine (U : Set Plane) (a b : Plane) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → Plane), v 0 = a ∧ v (Fin.last n) = b ∧
    ∀ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) ⊆ U
namespace JoinedByBrokenLine
theorem of_segment {U : Set Plane} {a b : Plane} (h : segment ℝ a b ⊆ U) :
    JoinedByBrokenLine U a b :=
  ⟨1, ![a, b], rfl, rfl, fun i => by fin_cases i; simpa using h⟩
protected theorem refl {U : Set Plane} {a : Plane} (ha : a ∈ U) :
    JoinedByBrokenLine U a a :=
  of_segment (by rw [segment_same]; exact Set.singleton_subset_iff.2 ha)
protected theorem symm {U : Set Plane} {a b : Plane} (h : JoinedByBrokenLine U a b) :
    JoinedByBrokenLine U b a := by
  obtain ⟨n, v, hv0, hvl, hvseg⟩ := h
  refine ⟨n, fun i => v i.rev, ?_, ?_, fun i => ?_⟩
  · simp only [Fin.rev_zero]
    exact hvl
  · simp only [Fin.rev_last]
    exact hv0
  · simp only [Fin.rev_castSucc, Fin.rev_succ]
    rw [segment_symm]
    exact hvseg i.rev
theorem snoc {U : Set Plane} {a b c : Plane} (hab : JoinedByBrokenLine U a b)
    (hseg : segment ℝ b c ⊆ U) : JoinedByBrokenLine U a c := by
  obtain ⟨n, v, hv0, hvl, hvseg⟩ := hab
  refine ⟨n + 1, Fin.snoc v c, ?_, Fin.snoc_last _ _, fun i => ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hv0]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_castSucc, hvl, Fin.succ_last, Fin.snoc_last]
      exact hseg
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hvseg j
protected theorem trans {U : Set Plane} {a b c : Plane} (hab : JoinedByBrokenLine U a b)
    (hbc : JoinedByBrokenLine U b c) : JoinedByBrokenLine U a c := by
  have aux : ∀ m (w : Fin (m + 1) → Plane), w 0 = b →
      (∀ i : Fin m, segment ℝ (w i.castSucc) (w i.succ) ⊆ U) →
      JoinedByBrokenLine U a (w (Fin.last m)) := by
    intro m
    induction m with
    | zero =>
      intro w hw0 _
      rw [Fin.last_zero, hw0]
      exact hab
    | succ m ih =>
      intro w hw0 hwseg
      have h1 : JoinedByBrokenLine U a (w (Fin.last m).castSucc) :=
        ih (fun j => w j.castSucc)
          (by simp only [Fin.castSucc_zero]; exact hw0)
          (fun j => by
            simp only [← Fin.succ_castSucc]
            exact hwseg j.castSucc)
      have h2 := h1.snoc (hwseg (Fin.last m))
      rwa [Fin.succ_last] at h2
  obtain ⟨m, w, hw0, hwl, hwseg⟩ := hbc
  have h := aux m w hw0 hwseg
  rwa [hwl] at h
theorem mono {U V : Set Plane} {a b : Plane} (h : JoinedByBrokenLine U a b) (hUV : U ⊆ V) :
    JoinedByBrokenLine V a b := by
  obtain ⟨n, v, hv0, hvl, hvseg⟩ := h
  exact ⟨n, v, hv0, hvl, fun i => (hvseg i).trans hUV⟩
end JoinedByBrokenLine
theorem IsPreconnected.joinedByBrokenLine {U : Set Plane} (hU : IsOpen U)
    (hconn : IsPreconnected U) {a b : Plane} (ha : a ∈ U) (hb : b ∈ U) :
    JoinedByBrokenLine U a b := by
  classical
  set W : Set Plane := {x | x ∈ U ∧ JoinedByBrokenLine U a x} with hW
  set W' : Set Plane := {x | x ∈ U ∧ ¬JoinedByBrokenLine U a x} with hW'
  have hWopen : IsOpen W := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, hxJ⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    refine ⟨ε, hε, fun y hy => ⟨hball hy, hxJ.trans (.of_segment ?_)⟩⟩
    exact ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy).trans hball
  have hW'open : IsOpen W' := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, hxN⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    refine ⟨ε, hε, fun y hy => ⟨hball hy, fun hyJ => hxN (hyJ.trans (.of_segment ?_))⟩⟩
    exact ((convex_ball x ε).segment_subset hy (Metric.mem_ball_self hε)).trans hball
  by_contra hbN
  have hsub : U ⊆ W ∪ W' := fun x hx => by
    by_cases hx' : JoinedByBrokenLine U a x
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨hx, hx'⟩
  have hne : (U ∩ W).Nonempty := ⟨a, ha, ha, .refl ha⟩
  have hne' : (U ∩ W').Nonempty := ⟨b, hb, hb, hbN⟩
  obtain ⟨x, -, ⟨-, hxJ⟩, ⟨-, hxN⟩⟩ := hconn W W' hWopen hW'open hsub hne hne'
  exact hxN hxJ
theorem IsPreconnected.thickening {A : Set Plane} (hA : IsPreconnected A)
    {ε : ℝ} (_ : 0 < ε) : IsPreconnected (Metric.thickening ε A) := by
  let add : Plane × Plane → Plane := fun p => p.1 + p.2
  have hball : IsPreconnected (Metric.ball (0 : Plane) ε) :=
    (convex_ball (0 : Plane) ε).isPreconnected
  have hprod : IsPreconnected (A ×ˢ Metric.ball (0 : Plane) ε) :=
    IsPreconnected.prod hA hball
  have hadd : Continuous add := continuous_fst.add continuous_snd
  have himage : add '' (A ×ˢ Metric.ball 0 ε) = Metric.thickening ε A := by
    rw [Metric.thickening_eq_biUnion_ball]
    ext x
    simp only [Set.mem_image, Set.mem_prod, Metric.mem_ball, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      simpa [add, dist_eq_norm] using hv
    · rintro ⟨a, ha, hxa⟩
      refine ⟨(a, x - a), ⟨ha, ?_⟩, ?_⟩
      · simpa [dist_eq_norm] using hxa
      · simp [add]
  rw [← himage]
  exact IsPreconnected.image hprod add hadd.continuousOn
theorem brokenLine_in_thickening_of_preconnected {A : Set Plane}
    (hA : IsPreconnected A) {a b : Plane} (ha : a ∈ A) (hb : b ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    JoinedByBrokenLine (Metric.thickening ε A) a b := by
  apply IsPreconnected.joinedByBrokenLine Metric.isOpen_thickening
    (IsPreconnected.thickening hA hε)
  · exact Metric.self_subset_thickening hε A ha
  · exact Metric.self_subset_thickening hε A hb
theorem brokenLine_in_thickening_inter_convexHull_of_preconnected {A : Set Plane}
    (hA : IsPreconnected A) {a b : Plane} (ha : a ∈ A) (hb : b ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    JoinedByBrokenLine (Metric.thickening ε A ∩ convexHull ℝ A) a b := by
  let U := Metric.thickening ε A ∩ convexHull ℝ A
  apply hA.induction₂ (fun x y => JoinedByBrokenLine U x y)
  · intro x hx
    filter_upwards [inter_mem_nhdsWithin A (Metric.ball_mem_nhds x hε)] with y hy
    apply JoinedByBrokenLine.of_segment
    intro z hz
    refine ⟨?_, segment_subset_convexHull hx hy.1 hz⟩
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x, hx, ?_⟩
    exact (convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy.2 hz
  · intro x y z _ _ _ hxy hyz
    exact hxy.trans hyz
  · intro x y _ _ hxy
    exact hxy.symm
  · exact ha
  · exact hb
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end
namespace LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
def enclosingTriangleVertices (R : ℝ) : Fin 3 → Plane :=
  ![planePoint (-3 * R) (-2 * R), planePoint (3 * R) (-2 * R), planePoint 0 (4 * R)]
theorem enclosingTriangleVertices_affineIndependent {R : ℝ} (hR : 0 < R) :
    AffineIndependent ℝ (enclosingTriangleVertices R) := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  simp only [planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
  nlinarith
theorem closedBall_subset_enclosingTriangle {R : ℝ} (hR : 0 < R) :
    Metric.closedBall (0 : Plane) R ⊆
      convexHull ℝ (Set.range (enclosingTriangleVertices R)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hx0 := PiLp.norm_apply_le (p := 2) x (0 : Fin 2)
  have hx1 := PiLp.norm_apply_le (p := 2) x (1 : Fin 2)
  simp only [Real.norm_eq_abs] at hx0 hx1
  have hx0lo : -R ≤ x 0 := by linarith [neg_abs_le (x 0)]
  have hx0hi : x 0 ≤ R := by linarith [le_abs_self (x 0)]
  have hx1lo : -R ≤ x 1 := by linarith [neg_abs_le (x 1)]
  have hx1hi : x 1 ≤ R := by linarith [le_abs_self (x 1)]
  let w : Fin 3 → ℝ :=
    ![(4 * R - x 1 - 2 * x 0) / (12 * R),
      (4 * R - x 1 + 2 * x 0) / (12 * R),
      (x 1 + 2 * R) / (6 * R)]
  apply mem_convexHull_range_fin3_of_weights _ x w
  · intro i
    fin_cases i
    · dsimp [w]
      exact div_nonneg (by linarith) (by positivity)
    · dsimp [w]
      exact div_nonneg (by linarith) (by positivity)
    · dsimp [w]
      exact div_nonneg (by linarith) (by positivity)
  · change (4 * R - x 1 - 2 * x 0) / (12 * R) +
        (4 * R - x 1 + 2 * x 0) / (12 * R) +
        (x 1 + 2 * R) / (6 * R) = 1
    field_simp [hR.ne']
    ring
  · ext i
    fin_cases i <;> simp [w, enclosingTriangleVertices, planePoint]
    all_goals field_simp [hR.ne']; ring
end LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle

section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
structure BrokenLineData (U : Set Plane) where
  n : ℕ
  vertex : Fin (n + 1) → Plane
  segment_subset : ∀ i : Fin n,
    segment ℝ (vertex i.castSucc) (vertex i.succ) ⊆ U
namespace BrokenLineData
variable {U : Set Plane} (B : BrokenLineData U)
def start : Plane := B.vertex 0
def finish : Plane := B.vertex (Fin.last B.n)
noncomputable def segmentFamilyChain {I : Type*} [Fintype I]
    (left right : I → Plane) : BrokenLineData (Set.univ : Set Plane) := by
  classical
  let m := Fintype.card I
  let e := Fintype.equivFin I
  let vertex : Fin (2 * m + 1) → Plane := fun k =>
    if hk : k.val < 2 * m then
      let i : Fin m := ⟨k.val / 2, by omega⟩
      if k.val % 2 = 0 then left (e.symm i) else right (e.symm i)
    else 0
  exact {
    n := 2 * m
    vertex := vertex
    segment_subset := fun _ _ _ => Set.mem_univ _ }
noncomputable def segmentFamilyIndex {I : Type*} [Fintype I]
    (left right : I → Plane) (i : I) :
    Fin (segmentFamilyChain left right).n :=
  ⟨2 * (Fintype.equivFin I i).val, by
    change 2 * (Fintype.equivFin I i).val < 2 * Fintype.card I
    omega⟩
theorem segmentFamilyChain_vertex_even {I : Type*} [Fintype I]
    (left right : I → Plane) (i : I) :
    (segmentFamilyChain left right).vertex
        ⟨2 * (Fintype.equivFin I i).val, by
          change 2 * (Fintype.equivFin I i).val < 2 * Fintype.card I + 1
          omega⟩ = left i := by
  classical
  simp only [segmentFamilyChain]
  rw [dif_pos (by omega)]
  have hmod : (2 * (Fintype.equivFin I i).val) % 2 = 0 := by omega
  rw [if_pos hmod]
  have hdiv : 2 * (Fintype.equivFin I i).val / 2 =
      (Fintype.equivFin I i).val := by omega
  have hi : (⟨2 * (Fintype.equivFin I i).val / 2, by omega⟩ :
      Fin (Fintype.card I)) = Fintype.equivFin I i := Fin.ext hdiv
  rw [hi, (Fintype.equivFin I).symm_apply_apply]
theorem segmentFamilyChain_vertex_odd {I : Type*} [Fintype I]
    (left right : I → Plane) (i : I) :
    (segmentFamilyChain left right).vertex
        ⟨2 * (Fintype.equivFin I i).val + 1, by
          change 2 * (Fintype.equivFin I i).val + 1 < 2 * Fintype.card I + 1
          omega⟩ = right i := by
  classical
  simp only [segmentFamilyChain]
  rw [dif_pos (by omega)]
  have hmod : (2 * (Fintype.equivFin I i).val + 1) % 2 ≠ 0 := by omega
  rw [if_neg hmod]
  have hdiv : (2 * (Fintype.equivFin I i).val + 1) / 2 =
      (Fintype.equivFin I i).val := by omega
  have hi : (⟨(2 * (Fintype.equivFin I i).val + 1) / 2, by omega⟩ :
      Fin (Fintype.card I)) = Fintype.equivFin I i := Fin.ext hdiv
  rw [hi, (Fintype.equivFin I).symm_apply_apply]
@[simp] theorem segmentFamilyIndex_castSucc {I : Type*} [Fintype I]
    (left right : I → Plane) (i : I) :
    (segmentFamilyIndex left right i).castSucc =
      ⟨2 * (Fintype.equivFin I i).val, by
        change 2 * (Fintype.equivFin I i).val < 2 * Fintype.card I + 1
        omega⟩ := rfl
@[simp] theorem segmentFamilyIndex_succ {I : Type*} [Fintype I]
    (left right : I → Plane) (i : I) :
    (segmentFamilyIndex left right i).succ =
      ⟨2 * (Fintype.equivFin I i).val + 1, by
        change 2 * (Fintype.equivFin I i).val + 1 < 2 * Fintype.card I + 1
        omega⟩ := rfl
theorem segmentFamilyChain_segment {I : Type*} [Fintype I]
    (left right : I → Plane) (i : I) :
    segment ℝ
        ((segmentFamilyChain left right).vertex
          (segmentFamilyIndex left right i).castSucc)
        ((segmentFamilyChain left right).vertex
          (segmentFamilyIndex left right i).succ) =
      segment ℝ (left i) (right i) := by
  rw [segmentFamilyIndex_castSucc, segmentFamilyIndex_succ,
    segmentFamilyChain_vertex_even, segmentFamilyChain_vertex_odd]
theorem exists_data_of_joined {a b : Plane} (h : JoinedByBrokenLine U a b) :
    ∃ B : BrokenLineData U, B.start = a ∧ B.finish = b := by
  obtain ⟨n, v, hv0, hvlast, hvseg⟩ := h
  exact ⟨⟨n, v, hvseg⟩, hv0, hvlast⟩
noncomputable def segmentLine (a b : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (b 1 - a 1) • cartesianX - (b 0 - a 0) • cartesianY -
    AffineMap.const ℝ Plane ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)
@[simp] theorem segmentLine_apply_left (a b : Plane) : segmentLine a b a = 0 := by
  simp [segmentLine]
@[simp] theorem segmentLine_apply_right (a b : Plane) : segmentLine a b b = 0 := by
  simp [segmentLine]
  ring
theorem segmentLine_eq_zero_of_mem_segment (a b : Plane) {x : Plane}
    (hx : x ∈ segment ℝ a b) : segmentLine a b x = 0 := by
  rw [segment_eq_image] at hx
  obtain ⟨t, -, rfl⟩ := hx
  simp [segmentLine]
  ring
theorem mem_segment_of_segmentLine_eq_zero {a b x : Plane} (hab : a ≠ b)
    (hline : segmentLine a b x = 0)
    (hx0 : x 0 ∈ Set.uIcc (a 0) (b 0))
    (hx1 : x 1 ∈ Set.uIcc (a 1) (b 1)) : x ∈ segment ℝ a b := by
  have hcoord : a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
    by_contra h
    push Not at h
    apply hab
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [segment_eq_image']
  rcases hcoord with h0 | h1
  · let t : ℝ := (x 0 - a 0) / (b 0 - a 0)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.mem_uIcc] at hx0
      rcases hx0 with hx0 | hx0
      · have hab0 : a 0 < b 0 := lt_of_le_of_ne (hx0.1.trans hx0.2) h0
        have hden : 0 < b 0 - a 0 := by linarith
        constructor
        · exact div_nonneg (by linarith) hden.le
        · exact (div_le_one hden).mpr (by linarith)
      · have hden : b 0 - a 0 < 0 := by
          have hba0 : b 0 < a 0 := lt_of_le_of_ne (hx0.1.trans hx0.2) h0.symm
          linarith
        constructor
        · exact div_nonneg_of_nonpos (by linarith) hden.le
        · exact (div_le_one_of_neg hden).mpr (by linarith)
    refine ⟨t, ht, ?_⟩
    ext i
    fin_cases i
    · dsimp [t]
      field_simp [sub_ne_zero.mpr h0.symm]
      ring
    · dsimp [t]
      simp [segmentLine] at hline
      field_simp [sub_ne_zero.mpr h0.symm]
      nlinarith
  · let t : ℝ := (x 1 - a 1) / (b 1 - a 1)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.mem_uIcc] at hx1
      rcases hx1 with hx1 | hx1
      · have hab1 : a 1 < b 1 := lt_of_le_of_ne (hx1.1.trans hx1.2) h1
        have hden : 0 < b 1 - a 1 := by linarith
        constructor
        · exact div_nonneg (by linarith) hden.le
        · exact (div_le_one hden).mpr (by linarith)
      · have hden : b 1 - a 1 < 0 := by
          have hba1 : b 1 < a 1 := lt_of_le_of_ne (hx1.1.trans hx1.2) h1.symm
          linarith
        constructor
        · exact div_nonneg_of_nonpos (by linarith) hden.le
        · exact (div_le_one_of_neg hden).mpr (by linarith)
    refine ⟨t, ht, ?_⟩
    ext i
    fin_cases i
    · dsimp [t]
      simp [segmentLine] at hline
      field_simp [sub_ne_zero.mpr h1.symm]
      nlinarith
    · dsimp [t]
      field_simp [sub_ne_zero.mpr h1.symm]
      ring
noncomputable def verticalLine (p : Plane) : Plane →ᵃ[ℝ] ℝ :=
  cartesianX - AffineMap.const ℝ Plane (p 0)
noncomputable def horizontalLine (p : Plane) : Plane →ᵃ[ℝ] ℝ :=
  cartesianY - AffineMap.const ℝ Plane (p 1)
@[simp] theorem verticalLine_apply_self (p : Plane) : verticalLine p p = 0 := by
  simp [verticalLine]
@[simp] theorem horizontalLine_apply_self (p : Plane) : horizontalLine p p = 0 := by
  simp [horizontalLine]
noncomputable def segmentLines : List (Plane →ᵃ[ℝ] ℝ) :=
  (Finset.univ : Finset (Fin B.n)).toList.map fun i =>
    segmentLine (B.vertex i.castSucc) (B.vertex i.succ)
noncomputable def vertexLines : List (Plane →ᵃ[ℝ] ℝ) :=
  (Finset.univ : Finset (Fin (B.n + 1))).toList.flatMap fun i =>
    [verticalLine (B.vertex i), horizontalLine (B.vertex i)]
noncomputable def arrangementLines : List (Plane →ᵃ[ℝ] ℝ) :=
  B.segmentLines ++ B.vertexLines
noncomputable def enclosingRadius : ℝ :=
  1 + ∑ i, ‖B.vertex i‖
theorem enclosingRadius_pos : 0 < B.enclosingRadius := by
  unfold enclosingRadius
  have hsum : 0 ≤ ∑ i, ‖B.vertex i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith
theorem vertex_mem_enclosingBall (i : Fin (B.n + 1)) :
    B.vertex i ∈ Metric.closedBall (0 : Plane) B.enclosingRadius := by
  rw [Metric.mem_closedBall, dist_zero_right]
  unfold enclosingRadius
  have hi : ‖B.vertex i‖ ≤ ∑ j, ‖B.vertex j‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  linarith
theorem segment_subset_enclosingBall (i : Fin B.n) :
    segment ℝ (B.vertex i.castSucc) (B.vertex i.succ) ⊆
      Metric.closedBall (0 : Plane) B.enclosingRadius :=
  (convex_closedBall (0 : Plane) B.enclosingRadius).segment_subset
    (B.vertex_mem_enclosingBall i.castSucc) (B.vertex_mem_enclosingBall i.succ)
noncomputable def enclosingMesh : TriangleMesh :=
  TriangleMesh.single (PolygonalCircle.enclosingTriangleVertices B.enclosingRadius)
    (PolygonalCircle.enclosingTriangleVertices_affineIndependent B.enclosingRadius_pos)
noncomputable def arrangementMesh : TriangleMesh :=
  B.enclosingMesh.refineByLines B.arrangementLines
theorem arrangementMesh_support :
    B.arrangementMesh.toPlaneComplex.support =
      convexHull ℝ (Set.range
        (PolygonalCircle.enclosingTriangleVertices B.enclosingRadius)) := by
  rw [arrangementMesh, TriangleMesh.refineByLines_support, enclosingMesh,
    TriangleMesh.single_support]
theorem segment_subset_arrangementMesh_support (i : Fin B.n) :
    segment ℝ (B.vertex i.castSucc) (B.vertex i.succ) ⊆
      B.arrangementMesh.toPlaneComplex.support := by
  rw [B.arrangementMesh_support]
  exact (B.segment_subset_enclosingBall i).trans
    (PolygonalCircle.closedBall_subset_enclosingTriangle B.enclosingRadius_pos)
theorem segmentLine_mem_arrangementLines (i : Fin B.n) :
    segmentLine (B.vertex i.castSucc) (B.vertex i.succ) ∈ B.arrangementLines := by
  simp [arrangementLines, segmentLines]
theorem verticalLine_mem_arrangementLines (i : Fin (B.n + 1)) :
    verticalLine (B.vertex i) ∈ B.arrangementLines := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by simp⟩
theorem horizontalLine_mem_arrangementLines (i : Fin (B.n + 1)) :
    horizontalLine (B.vertex i) ∈ B.arrangementLines := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by simp⟩
theorem arrangementMesh_monochromatic_segmentLine (i : Fin B.n) :
    B.arrangementMesh.IsMonochromatic
      (segmentLine (B.vertex i.castSucc) (B.vertex i.succ)) := by
  exact B.enclosingMesh.refineByLines_isMonochromatic_of_mem B.arrangementLines
    (B.segmentLine_mem_arrangementLines i)
theorem arrangementMesh_monochromatic_verticalLine (i : Fin (B.n + 1)) :
    B.arrangementMesh.IsMonochromatic (verticalLine (B.vertex i)) := by
  exact B.enclosingMesh.refineByLines_isMonochromatic_of_mem B.arrangementLines
    (B.verticalLine_mem_arrangementLines i)
theorem arrangementMesh_monochromatic_horizontalLine (i : Fin (B.n + 1)) :
    B.arrangementMesh.IsMonochromatic (horizontalLine (B.vertex i)) := by
  exact B.enclosingMesh.refineByLines_isMonochromatic_of_mem B.arrangementLines
    (B.horizontalLine_mem_arrangementLines i)
end BrokenLineData
namespace TriangleMesh
variable (M : TriangleMesh)
theorem exists_zero_face_of_mem_support {f : Plane →ᵃ[ℝ] ℝ}
    (hmono : M.IsMonochromatic f) {x : Plane} (hx : x ∈ M.toPlaneComplex.support)
    (hfx : f x = 0) :
    ∃ s ∈ M.toPlaneComplex.simplexes,
      x ∈ M.toPlaneComplex.cellCarrier s ∧ ∀ v ∈ s, f (M.position v) = 0 := by
  rw [M.toPlaneComplex_support] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨t, ht, hxt⟩ := hx
  obtain ⟨w, hwsupp, hw0, hw1, hweval⟩ :=
    M.toPlaneComplex.exists_weights_of_mem_cellCarrier hxt
  change M.Vertex → ℝ at w
  change ∀ v : M.Vertex, 0 ≤ w v at hw0
  change (∑ v : M.Vertex, w v) = 1 at hw1
  change (∑ v : M.Vertex, w v • M.position v) = x at hweval
  have hsum : ∑ v ∈ t, w v = 1 := by
    exact (Finset.sum_subset (Finset.subset_univ t)
      (fun v _ hv => hwsupp v hv)).trans hw1
  have hfeval : ∑ v ∈ t, w v * f (M.position v) = 0 := by
    have hcomb : t.affineCombination ℝ M.position w = x := by
      rw [t.affineCombination_eq_linear_combination M.position w hsum]
      exact (Finset.sum_subset (Finset.subset_univ t)
        (fun v _ hv => by rw [hwsupp v hv, zero_smul])).trans hweval
    have hmap := t.map_affineCombination M.position w hsum f
    rw [hcomb, hfx] at hmap
    simpa [Finset.affineCombination_eq_linear_combination, hsum] using hmap.symm
  let s : Finset M.Vertex := t.filter fun v => f (M.position v) = 0
  have hzero : ∀ v ∈ t, v ∉ s → w v = 0 := by
    intro v hvt hvs
    have hfv : f (M.position v) ≠ 0 := by simpa [s, hvt] using hvs
    rcases hmono t ht with hpos | hneg
    · have hterm : w v * f (M.position v) = 0 := by
        apply (Finset.sum_eq_zero_iff_of_nonneg (s := t) (f := fun u =>
          w u * f (M.position u)) (fun u hu => mul_nonneg (hw0 u) (hpos u hu))).mp hfeval v hvt
      exact (mul_eq_zero.mp hterm).resolve_right hfv
    · have hterm : w v * (-f (M.position v)) = 0 := by
        have hsumNeg : ∑ u ∈ t, w u * (-f (M.position u)) = 0 := by
          calc
            ∑ u ∈ t, w u * (-f (M.position u)) =
                -(∑ u ∈ t, w u * f (M.position u)) := by
              simp only [mul_neg, Finset.sum_neg_distrib]
            _ = 0 := by rw [hfeval]; simp
        apply (Finset.sum_eq_zero_iff_of_nonneg (s := t) (f := fun u =>
          w u * (-f (M.position u))) (fun u hu =>
            mul_nonneg (hw0 u) (neg_nonneg.mpr (hneg u hu)))).mp hsumNeg v hvt
      exact (mul_eq_zero.mp hterm).resolve_right (neg_ne_zero.mpr hfv)
  have hsne : s.Nonempty := by
    by_contra hs
    have hsEmpty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hwAll : ∀ v, w v = 0 := by
      intro v
      by_cases hvt : v ∈ t
      · exact hzero v hvt (by simp [hsEmpty])
      · exact hwsupp v hvt
    have : (∑ v, w v) = 0 := by simp [hwAll]
    exact one_ne_zero (hw1.symm.trans this)
  have hst : s ⊆ t := Finset.filter_subset _ _
  have hsface : s ∈ M.toPlaneComplex.simplexes :=
    M.toPlaneComplex.down_closed t
      (M.mem_faces_iff.mpr ⟨Finset.card_pos.mp (by rw [M.card_triangle t ht]; omega),
        t, ht, subset_rfl⟩) s hst hsne
  refine ⟨s, hsface, ?_, ?_⟩
  · rw [← hweval]
    apply M.toPlaneComplex.baryEval_mem_cellCarrier
    · intro v hvs
      by_cases hvt : v ∈ t
      · exact hzero v hvt hvs
      · exact hwsupp v hvt
    · exact hw0
    · exact hw1
  · intro v hv
    exact (Finset.mem_filter.mp hv).2
theorem exists_vertex_position_eq_of_monochromatic_coordinates (p : Plane)
    (hp : p ∈ M.toPlaneComplex.support)
    (hx : M.IsMonochromatic (BrokenLineData.verticalLine p))
    (hy : M.IsMonochromatic (BrokenLineData.horizontalLine p)) :
    ∃ v : M.Vertex, M.toPlaneComplex.position v = p ∧
      ({v} : Finset M.Vertex) ∈ M.toPlaneComplex.simplexes := by
  obtain ⟨s, hs, hps, hs0⟩ := M.exists_zero_face_of_mem_support hx hp
    (BrokenLineData.verticalLine_apply_self p)
  obtain ⟨t, ht, hpt, ht0⟩ := M.exists_zero_face_of_mem_support hy hp
    (BrokenLineData.horizontalLine_apply_self p)
  have hpInter : p ∈ M.toPlaneComplex.cellCarrier (s ∩ t) := by
    have hface := M.toPlaneComplex.face_inter s hs t ht
    have hmem : p ∈ M.toPlaneComplex.cellCarrier s ∩
        M.toPlaneComplex.cellCarrier t := ⟨hps, hpt⟩
    change p ∈ convexHull ℝ
        (M.toPlaneComplex.position '' (s : Set M.toPlaneComplex.Vertex)) ∩
      convexHull ℝ (M.toPlaneComplex.position '' (t : Set M.toPlaneComplex.Vertex)) at hmem
    rw [hface] at hmem
    exact hmem
  have hne : (s ∩ t).Nonempty := by
    by_contra h
    have hempty : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty, PlaneComplex.cellCarrier] at hpInter
    simp at hpInter
  obtain ⟨v, hv⟩ := hne
  refine ⟨v, plane_ext ?_ ?_, ?_⟩
  · have hv0 := hs0 v (Finset.mem_of_mem_inter_left hv)
    change M.toPlaneComplex.position v 0 - p 0 = 0 at hv0
    exact sub_eq_zero.mp hv0
  · have hv1 := ht0 v (Finset.mem_of_mem_inter_right hv)
    change M.toPlaneComplex.position v 1 - p 1 = 0 at hv1
    exact sub_eq_zero.mp hv1
  · exact M.toPlaneComplex.down_closed s hs {v}
      (by
        intro w hw
        simp only [Finset.mem_singleton] at hw
        subst w
        exact Finset.mem_of_mem_inter_left hv)
      (Finset.singleton_nonempty _)
theorem nonneg_on_face_of_monochromatic_of_pos {f : Plane →ᵃ[ℝ] ℝ}
    (hmono : M.IsMonochromatic f) {s : Finset M.Vertex}
    (hs : s ∈ M.toPlaneComplex.simplexes) {x : Plane}
    (hxs : x ∈ M.toPlaneComplex.cellCarrier s) (hfx : 0 < f x) :
    ∀ v ∈ s, 0 ≤ f (M.position v) := by
  obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
  rcases hmono t ht with hnonneg | hnonpos
  · exact fun v hv => hnonneg v (hst hv)
  · exfalso
    have hxnonpos : f x ≤ 0 := by
      apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage f) hxs
      rintro y ⟨v, hv, rfl⟩
      exact hnonpos v (hst hv)
    linarith
theorem nonpos_on_face_of_monochromatic_of_neg {f : Plane →ᵃ[ℝ] ℝ}
    (hmono : M.IsMonochromatic f) {s : Finset M.Vertex}
    (hs : s ∈ M.toPlaneComplex.simplexes) {x : Plane}
    (hxs : x ∈ M.toPlaneComplex.cellCarrier s) (hfx : f x < 0) :
    ∀ v ∈ s, f (M.position v) ≤ 0 := by
  obtain ⟨-, t, ht, hst⟩ := M.mem_faces_iff.mp hs
  rcases hmono t ht with hnonneg | hnonpos
  · exfalso
    have hxnonneg : 0 ≤ f x := by
      apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage f) hxs
      rintro y ⟨v, hv, rfl⟩
      exact hnonneg v (hst hv)
    linarith
  · exact fun v hv => hnonpos v (hst hv)
end TriangleMesh
namespace PlaneComplex
variable (K : PlaneComplex)
theorem card_le_two_of_vertices_mem_segment {s : Finset K.Vertex}
    (hs : s ∈ K.simplexes) {a b : Plane}
    (hseg : ∀ v ∈ s, K.position v ∈ segment ℝ a b) : s.card ≤ 2 := by
  classical
  let A : Finset Plane := s.image K.position
  have hAI : AffineIndependent ℝ ((↑) : A → Plane) := by
    apply affineIndependent_finset_coe (K.affineIndependent s hs)
    intro x hx
    obtain ⟨v, hvs, hvx⟩ := Finset.mem_image.mp hx
    exact ⟨⟨v, hvs⟩, hvx⟩
  have hspan : (A : Set Plane) ⊆
      affineSpan ℝ (({a, b} : Finset Plane) : Set Plane) := by
    intro x hx
    obtain ⟨v, hvs, hvx⟩ := Finset.mem_image.mp hx
    rw [← hvx]
    apply convexHull_subset_affineSpan
      (({a, b} : Finset Plane) : Set Plane)
    simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using
      hseg v hvs
  have hcard := hAI.card_le_card_of_subset_affineSpan (t := {a, b}) hspan
  calc
    s.card = A.card := by
      symm
      exact Finset.card_image_iff.mpr K.position_injective.injOn
    _ ≤ ({a, b} : Finset Plane).card := hcard
    _ ≤ 2 := Finset.card_le_two
theorem exists_vertex_pair_segment_of_mem_cellCarrier {s : Finset K.Vertex}
    (hs : s ∈ K.simplexes) (hcard : s.card ≤ 2) {x : Plane}
    (hx : x ∈ K.cellCarrier s) :
    ∃ v w : K.Vertex, v ∈ s ∧ w ∈ s ∧
      x ∈ segment ℝ (K.position v) (K.position w) := by
  have hpos : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem s hs)
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with hone | htwo
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
    refine ⟨v, v, by simp, by simp, ?_⟩
    simpa [PlaneComplex.cellCarrier, segment_same] using hx
  · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp htwo
    refine ⟨v, w, by simp, by simp, ?_⟩
    rw [PlaneComplex.cellCarrier] at hx
    have himage : K.position ''
        (({v, w} : Finset K.Vertex) : Set K.Vertex) =
        {K.position v, K.position w} := by
      ext y
      simp [eq_comm]
    rwa [himage, convexHull_pair] at hx
def vertexGraph : SimpleGraph K.Vertex where
  Adj v w := v ≠ w ∧ ({v, w} : Finset K.Vertex) ∈ K.simplexes
  symm := ⟨by
    rintro v w ⟨hvw, hedge⟩
    exact ⟨hvw.symm, by simpa [Finset.pair_comm] using hedge⟩⟩
  loopless := ⟨by
    rintro v ⟨hvv, -⟩
    exact hvv rfl⟩
theorem vertexGraph_adj_iff {v w : K.Vertex} :
    K.vertexGraph.Adj v w ↔
      v ≠ w ∧ ({v, w} : Finset K.Vertex) ∈ K.simplexes := Iff.rfl
theorem position_mem_support_of_mem_walk {u v w : K.Vertex}
    (p : K.vertexGraph.Walk u v)
    (hv : ({v} : Finset K.Vertex) ∈ K.simplexes)
    (hw : w ∈ p.support) : K.position w ∈ K.support := by
  rcases SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mp hw with hwv | ⟨e, he, hwe⟩
  · rw [hwv]
    exact K.cellCarrier_subset_support hv
      (subset_convexHull ℝ _ ⟨v, Finset.mem_singleton_self _, rfl⟩)
  · induction e using Sym2.inductionOn with
    | hf a b =>
        rcases Sym2.mem_iff.mp hwe with hwa | hwb
        · rw [hwa]
          have hab := p.adj_of_mem_edges he
          exact K.cellCarrier_subset_support hab.2
            (subset_convexHull ℝ _ ⟨a, by simp, rfl⟩)
        · rw [hwb]
          have hab := p.adj_of_mem_edges he
          exact K.cellCarrier_subset_support hab.2
            (subset_convexHull ℝ _ ⟨b, by simp, rfl⟩)
noncomputable def inducedBy (p : K.Vertex → Prop) : PlaneComplex := by
  classical
  exact {
    Vertex := K.Vertex
    position := K.position
    position_injective := K.position_injective
    simplexes := K.simplexes.filter fun s => ∀ v ∈ s, p v
    nonempty_of_mem := by
      intro s hs
      exact K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
    card_le_three := by
      intro s hs
      exact K.card_le_three s (Finset.mem_filter.mp hs).1
    down_closed := by
      intro s hs t hts ht
      obtain ⟨hsK, hsp⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      exact ⟨K.down_closed s hsK t hts ht, fun v hv => hsp v (hts hv)⟩
    affineIndependent := by
      intro s hs
      exact K.affineIndependent s (Finset.mem_filter.mp hs).1
    face_inter := by
      intro s hs t ht
      exact K.face_inter s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }
@[simp] theorem inducedBy_position (p : K.Vertex → Prop) :
    (K.inducedBy p).position = K.position := rfl
@[simp] theorem inducedBy_cellCarrier (p : K.Vertex → Prop) (s : Finset K.Vertex) :
    (K.inducedBy p).cellCarrier s = K.cellCarrier s := rfl
theorem mem_inducedBy_simplexes_iff (p : K.Vertex → Prop) {s : Finset K.Vertex} :
    s ∈ (K.inducedBy p).simplexes ↔ s ∈ K.simplexes ∧ ∀ v ∈ s, p v := by
  classical
  change s ∈ K.simplexes.filter (fun t => ∀ v ∈ t, p v) ↔ _
  exact Finset.mem_filter

end PlaneComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
open BrokenLineData

theorem TriangleMesh.face_on_marked_segment (M : TriangleMesh) (a b : Plane)
    (hsline : M.IsMonochromatic (segmentLine a b))
    (hvA : M.IsMonochromatic (verticalLine a)) (hhA : M.IsMonochromatic (horizontalLine a))
    (hvB : M.IsMonochromatic (verticalLine b)) (hhB : M.IsMonochromatic (horizontalLine b))
    {x : Plane} (hx : x ∈ segment ℝ a b) (hxSupport : x ∈ M.toPlaneComplex.support) :
    ∃ s ∈ M.toPlaneComplex.simplexes, x ∈ M.toPlaneComplex.cellCarrier s ∧
      ∀ v ∈ s, M.toPlaneComplex.position v ∈ segment ℝ a b := by
  by_cases hab : a = b
  · have hxa : x = a := by
      rw [hab, segment_same, Set.mem_singleton_iff] at hx
      exact hx.trans hab.symm
    obtain ⟨v, hvpos, hvface⟩ := M.exists_vertex_position_eq_of_monochromatic_coordinates a (by simpa only [hxa] using hxSupport) hvA hhA
    refine ⟨{v}, hvface, ?_, ?_⟩
    · rw [hxa]
      exact subset_convexHull ℝ _ ⟨v, Finset.mem_singleton_self v, hvpos⟩
    · intro w hw
      have hwv : w = v := Finset.mem_singleton.mp hw
      subst w
      change M.toPlaneComplex.position v ∈ segment ℝ a b
      rw [hvpos]
      exact left_mem_segment ℝ a b
  · by_cases hxa : x = a
    · obtain ⟨v, hvpos, hvface⟩ := M.exists_vertex_position_eq_of_monochromatic_coordinates a (by simpa only [hxa] using hxSupport) hvA hhA
      refine ⟨{v}, hvface, ?_, ?_⟩
      · rw [hxa]
        exact subset_convexHull ℝ _ ⟨v, Finset.mem_singleton_self v, hvpos⟩
      · intro w hw
        have hwv : w = v := Finset.mem_singleton.mp hw
        subst w
        change M.toPlaneComplex.position v ∈ segment ℝ a b
        rw [hvpos]
        exact left_mem_segment ℝ a b
    · by_cases hxb : x = b
      · obtain ⟨v, hvpos, hvface⟩ := M.exists_vertex_position_eq_of_monochromatic_coordinates b (by simpa only [hxb] using hxSupport) hvB hhB
        refine ⟨{v}, hvface, ?_, ?_⟩
        · rw [hxb]
          exact subset_convexHull ℝ _ ⟨v, Finset.mem_singleton_self v, hvpos⟩
        · intro w hw
          have hwv : w = v := Finset.mem_singleton.mp hw
          subst w
          change M.toPlaneComplex.position v ∈ segment ℝ a b
          rw [hvpos]
          exact right_mem_segment ℝ a b
      · obtain ⟨s, hs, hxs, hsline⟩ := M.exists_zero_face_of_mem_support
          (hsline) hxSupport
          (segmentLine_eq_zero_of_mem_segment a b hx)
        have ht : ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap a b t = x := by
          rw [segment_eq_image_lineMap] at hx
          obtain ⟨t, ht, htx⟩ := hx
          refine ⟨t, ⟨?_, ?_⟩, htx⟩
          · apply lt_of_le_of_ne ht.1
            intro hzero
            apply hxa
            rw [← htx, ← hzero]
            simp
          · apply lt_of_le_of_ne ht.2
            intro hone
            apply hxb
            rw [← htx, hone]
            simp
        obtain ⟨t, ht, htx⟩ := ht
        have hxcoord0 : x 0 = (1 - t) * a 0 + t * b 0 := by
          rw [← htx]
          simp [AffineMap.lineMap_apply_module]
        have hxcoord1 : x 1 = (1 - t) * a 1 + t * b 1 := by
          rw [← htx]
          simp [AffineMap.lineMap_apply_module]
        refine ⟨s, hs, hxs, ?_⟩
        intro v hv
        have hvline := hsline v hv
        change segmentLine a b (M.toPlaneComplex.position v) = 0 at hvline
        apply mem_segment_of_segmentLine_eq_zero hab hvline
        · by_cases h0 : a 0 = b 0
          · rw [h0, Set.uIcc_self]
            have h1 : a 1 ≠ b 1 := by
              intro h1
              apply hab
              ext k
              fin_cases k
              · exact h0
              · exact h1
            have hprod : (b 1 - a 1) * (M.toPlaneComplex.position v 0 - a 0) = 0 := by
              simp only [segmentLine, Fin.isValue, AffineMap.coe_sub, AffineMap.coe_smul,
                AffineMap.coe_const, Pi.sub_apply, Pi.smul_apply, cartesianX_apply, smul_eq_mul,
                cartesianY_apply, Function.const_apply] at hvline
              rw [h0] at hvline
              ring_nf at hvline ⊢
              rw [h0]
              exact hvline
            calc
              M.toPlaneComplex.position v 0 = a 0 := sub_eq_zero.mp
                ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h1.symm))
              _ = b 0 := h0
          · rcases lt_or_gt_of_ne h0 with hlt | hgt
            · rw [Set.uIcc_of_le hlt.le, Set.mem_Icc]
              have hxlo : 0 < verticalLine a x := by
                change 0 < x 0 - a 0
                rw [hxcoord0]
                nlinarith [ht.1, ht.2]
              have hxhi : verticalLine b x < 0 := by
                change x 0 - b 0 < 0
                rw [hxcoord0]
                nlinarith [ht.1, ht.2]
              have hlo := M.nonneg_on_face_of_monochromatic_of_pos
                (hvA) hs hxs hxlo v hv
              have hhi := M.nonpos_on_face_of_monochromatic_of_neg
                (hvB) hs hxs hxhi v hv
              change 0 ≤ M.toPlaneComplex.position v 0 - a 0 at hlo
              change M.toPlaneComplex.position v 0 - b 0 ≤ 0 at hhi
              constructor <;> linarith
            · rw [Set.uIcc_of_ge hgt.le, Set.mem_Icc]
              have hxhi : verticalLine a x < 0 := by
                change x 0 - a 0 < 0
                rw [hxcoord0]
                nlinarith [ht.1, ht.2]
              have hxlo : 0 < verticalLine b x := by
                change 0 < x 0 - b 0
                rw [hxcoord0]
                nlinarith [ht.1, ht.2]
              have hhi := M.nonpos_on_face_of_monochromatic_of_neg
                (hvA) hs hxs hxhi v hv
              have hlo := M.nonneg_on_face_of_monochromatic_of_pos
                (hvB) hs hxs hxlo v hv
              change M.toPlaneComplex.position v 0 - a 0 ≤ 0 at hhi
              change 0 ≤ M.toPlaneComplex.position v 0 - b 0 at hlo
              constructor <;> linarith
        · by_cases h1 : a 1 = b 1
          · rw [h1, Set.uIcc_self]
            have h0 : a 0 ≠ b 0 := by
              intro h0
              apply hab
              ext k
              fin_cases k
              · exact h0
              · exact h1
            have hprod : (b 0 - a 0) * (M.toPlaneComplex.position v 1 - a 1) = 0 := by
              simp only [segmentLine, Fin.isValue, AffineMap.coe_sub, AffineMap.coe_smul,
                AffineMap.coe_const, Pi.sub_apply, Pi.smul_apply, cartesianX_apply, smul_eq_mul,
                cartesianY_apply, Function.const_apply] at hvline
              rw [h1] at hvline
              ring_nf at hvline ⊢
              rw [h1]
              linarith
            calc
              M.toPlaneComplex.position v 1 = a 1 := sub_eq_zero.mp
                ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h0.symm))
              _ = b 1 := h1
          · rcases lt_or_gt_of_ne h1 with hlt | hgt
            · rw [Set.uIcc_of_le hlt.le, Set.mem_Icc]
              have hxlo : 0 < horizontalLine a x := by
                change 0 < x 1 - a 1
                rw [hxcoord1]
                nlinarith [ht.1, ht.2]
              have hxhi : horizontalLine b x < 0 := by
                change x 1 - b 1 < 0
                rw [hxcoord1]
                nlinarith [ht.1, ht.2]
              have hlo := M.nonneg_on_face_of_monochromatic_of_pos
                (hhA) hs hxs hxlo v hv
              have hhi := M.nonpos_on_face_of_monochromatic_of_neg
                (hhB) hs hxs hxhi v hv
              change 0 ≤ M.toPlaneComplex.position v 1 - a 1 at hlo
              change M.toPlaneComplex.position v 1 - b 1 ≤ 0 at hhi
              constructor <;> linarith
            · rw [Set.uIcc_of_ge hgt.le, Set.mem_Icc]
              have hxhi : horizontalLine a x < 0 := by
                change x 1 - a 1 < 0
                rw [hxcoord1]
                nlinarith [ht.1, ht.2]
              have hxlo : 0 < horizontalLine b x := by
                change 0 < x 1 - b 1
                rw [hxcoord1]
                nlinarith [ht.1, ht.2]
              have hhi := M.nonpos_on_face_of_monochromatic_of_neg
                (hhA) hs hxs hxhi v hv
              have hlo := M.nonneg_on_face_of_monochromatic_of_pos
                (hhB) hs hxs hxlo v hv
              change M.toPlaneComplex.position v 1 - a 1 ≤ 0 at hhi
              change 0 ≤ M.toPlaneComplex.position v 1 - b 1 at hlo
              constructor <;> linarith


end LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace OMA.MarkedPlanarSegments
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open BrokenLineData

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def face {V : Type} (p : V → Plane) (s : Finset V) : Set Plane := convexHull ℝ (p '' (s : Set V))

def carrier {V : Type} (p : V → Plane) (F : Finset (Finset V)) : Set Plane := ⋃ t ∈ F, face p t

def mesh {V : Type} [DecidableEq V] (p : V → Plane) (F : Finset (Finset V)) : Prop :=
  Function.Injective p ∧ (∀ t ∈ F, t.card = 3) ∧ (∀ t ∈ F, AffineIndependent ℝ (fun v : t => p v)) ∧
    (∀ s ∈ F, ∀ t ∈ F, face p s ∩ face p t = face p (s ∩ t))

def represents {V : Type} (p : V → Plane) (F : Finset (Finset V)) (a b : Plane) : Prop :=
  ∀ x ∈ segment ℝ a b, x ∈ carrier p F → ∃ t ∈ F, ∃ s ⊆ t, s.Nonempty ∧ s.card ≤ 2 ∧
    x ∈ face p s ∧ ∀ v ∈ s, p v ∈ segment ℝ a b

def Marks : Prop := ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (k : I → Plane) (p : V → Plane) (F : Finset (Finset V)), mesh p F →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (q : W → Plane) (T : Finset (Finset W)),
      mesh q T ∧ carrier q T = carrier p F ∧ (∀ t ∈ T, ∃ u ∈ F, face q t ⊆ face p u) ∧
        ∀ i j, represents q T (k i) (k j)

private noncomputable def lines {I : Type} [Fintype I] (k : I → Plane) : List (Plane →ᵃ[ℝ] ℝ) :=
  (Finset.univ : Finset (I × I)).toList.flatMap fun ij =>
    [segmentLine (k ij.1) (k ij.2), verticalLine (k ij.1), horizontalLine (k ij.1),
      verticalLine (k ij.2), horizontalLine (k ij.2)]

theorem markAll : Marks := by
  intro I V fi fv vd k p F hmesh
  classical
  let M : TriangleMesh := {
    Vertex := V
    position := p
    triangles := F
    position_injective := hmesh.1
    card_triangle := hmesh.2.1
    affineIndependent_triangle := hmesh.2.2.1
    triangle_inter := hmesh.2.2.2 }
  let R := M.refineByLines (lines k)
  have hr : carrier R.position R.triangles = R.toPlaneComplex.support := R.toPlaneComplex_support.symm
  have hsub := M.refineByLines_subdivides (lines k)
  refine ⟨R.Vertex, R.vertexFintype, R.vertexDecidableEq, R.position, R.triangles,
    ⟨R.position_injective, R.card_triangle, R.affineIndependent_triangle, R.triangle_inter⟩,
    hr.trans (hsub.1.trans M.toPlaneComplex_support), ?_, ?_⟩
  · intro t ht
    have htne : t.Nonempty := Finset.card_pos.mp (by rw [R.card_triangle t ht]; decide)
    obtain ⟨s, hs, hts⟩ := hsub.2 t (R.mem_faces_iff.mpr ⟨htne, t, ht, subset_rfl⟩)
    obtain ⟨_, u, hu, hsu⟩ := M.mem_faces_iff.mp hs
    exact ⟨u, hu, hts.trans (convexHull_mono (Set.image_mono hsu))⟩
  · intro i j x hx hs
    have hm : ∀ g ∈ [segmentLine (k i) (k j), verticalLine (k i), horizontalLine (k i),
        verticalLine (k j), horizontalLine (k j)], R.IsMonochromatic g := by
      intro g hg
      apply M.refineByLines_isMonochromatic_of_mem (lines k)
      exact List.mem_flatMap.mpr ⟨(i,j), by simp, hg⟩
    obtain ⟨s, hface, hxs, hv⟩ := R.face_on_marked_segment (k i) (k j)
      (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp)) hx (hr ▸ hs)
    obtain ⟨hne, t, ht, hst⟩ := R.mem_faces_iff.mp hface
    exact ⟨t, ht, s, hst, hne, R.toPlaneComplex.card_le_two_of_vertices_mem_segment hface hv, hxs, hv⟩

end OMA.MarkedPlanarSegments

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H1 := OMA.MarkedPlanarSegments.markAll
