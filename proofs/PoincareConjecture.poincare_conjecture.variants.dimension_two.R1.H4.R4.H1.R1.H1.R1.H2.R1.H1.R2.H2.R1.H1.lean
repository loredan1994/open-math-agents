import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib
/- Copyright (c) 2026 ClassificationOfSurfaces contributors, Apache-2.0. Source e3c7230fe78d7b056a415d9ecae6f77887046b32, ported to Lean 4.33.1. -/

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
abbrev GeometricRealization (V : Type*) [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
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
noncomputable abbrev trans {K : IntrinsicTwoComplex}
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

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
theorem affineIndependent_comp_of_injOn_convexHull
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p)
    (f : Plane →ᵃ[ℝ] V)
    (hf : Set.InjOn f (convexHull ℝ (Set.range p))) :
    AffineIndependent ℝ (f ∘ p) := by
  classical
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ hw₁ hw₂ hw
  let B : ℝ := ∑ i : Fin 3, (|w₁ i| + |w₂ i|)
  have hB : 0 ≤ B := by
    exact Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  let r : ℝ := (6 * (B + 1))⁻¹
  have hden : 0 < 6 * (B + 1) := mul_pos (by norm_num) (by linarith)
  have hr : 0 < r := inv_pos.mpr hden
  have hrmul : r * (B + 1) = 1 / 6 := by
    dsimp only [r]
    rw [inv_mul_eq_div]
    field_simp [ne_of_gt hden]
  let u : Fin 3 → ℝ := fun _ => 1 / 3
  let x : Fin 3 → ℝ := AffineMap.lineMap u w₁ r
  let y : Fin 3 → ℝ := AffineMap.lineMap u w₂ r
  have hw₁lower (i : Fin 3) : -B ≤ w₁ i := by
    have hi :
        |w₁ i| ≤ ∑ j : Fin 3, (|w₁ j| + |w₂ j|) := by
      apply le_trans (le_add_of_nonneg_right (abs_nonneg (w₂ i)))
      exact Finset.single_le_sum
        (fun j _ => add_nonneg (abs_nonneg (w₁ j)) (abs_nonneg (w₂ j)))
        (Finset.mem_univ i)
    exact (neg_le_of_abs_le hi)
  have hw₂lower (i : Fin 3) : -B ≤ w₂ i := by
    have hi :
        |w₂ i| ≤ ∑ j : Fin 3, (|w₁ j| + |w₂ j|) := by
      apply le_trans (le_add_of_nonneg_left (abs_nonneg (w₁ i)))
      exact Finset.single_le_sum
        (fun j _ => add_nonneg (abs_nonneg (w₁ j)) (abs_nonneg (w₂ j)))
        (Finset.mem_univ i)
    exact (neg_le_of_abs_le hi)
  have hx0 (i : Fin 3) : 0 ≤ x i := by
    have hmul := mul_le_mul_of_nonneg_left (hw₁lower i) hr.le
    dsimp only [x, u]
    rw [AffineMap.lineMap_apply_module]
    change 0 ≤ (1 - r) * (1 / 3) + r * w₁ i
    nlinarith
  have hy0 (i : Fin 3) : 0 ≤ y i := by
    have hmul := mul_le_mul_of_nonneg_left (hw₂lower i) hr.le
    dsimp only [y, u]
    rw [AffineMap.lineMap_apply_module]
    change 0 ≤ (1 - r) * (1 / 3) + r * w₂ i
    nlinarith
  have hu : ∑ i : Fin 3, u i = 1 := by
    simp [u]
  have hxsum : ∑ i : Fin 3, x i = 1 := by
    simp only [x, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu, hw₁]
    ring
  have hysum : ∑ i : Fin 3, y i = 1 := by
    simp only [y, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu, hw₂]
    ring
  let px := Finset.univ.affineCombination ℝ p x
  let py := Finset.univ.affineCombination ℝ p y
  have hpx : px ∈ convexHull ℝ (Set.range p) := by
    exact affineCombination_mem_convexHull (fun i _ => hx0 i) hxsum
  have hpy : py ∈ convexHull ℝ (Set.range p) := by
    exact affineCombination_mem_convexHull (fun i _ => hy0 i) hysum
  have hfw :
      f (Finset.univ.affineCombination ℝ p w₁) =
        f (Finset.univ.affineCombination ℝ p w₂) := by
    rw [Finset.univ.map_affineCombination p w₁ hw₁ f,
      Finset.univ.map_affineCombination p w₂ hw₂ f]
    exact hw
  have hfxy : f px = f py := by
    change
      f (Finset.univ.affineCombination ℝ p x) =
        f (Finset.univ.affineCombination ℝ p y)
    rw [← Finset.univ.lineMap_affineCombination u w₁ r p,
      ← Finset.univ.lineMap_affineCombination u w₂ r p,
      f.apply_lineMap, f.apply_lineMap, hfw]
  have hpxy : px = py := hf hpx hpy hfxy
  have hxy : x = y :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).mp hp
      x y hxsum hysum hpxy
  funext i
  have hi := congrFun hxy i
  dsimp only [x, y, u] at hi
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hi
  change (1 - r) * (1 / 3) + r * w₁ i =
    (1 - r) * (1 / 3) + r * w₂ i at hi
  exact (mul_left_cancel₀ hr.ne' (by linarith : r * w₁ i = r * w₂ i))
end LeanEval.Topology.ClassificationOfSurfaces.Moise

section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
@[simp] theorem zmod3_three_add (i : ZMod 3) : 3 + i = i :=
  (by decide : ∀ i : ZMod 3, 3 + i = i) i
@[simp] theorem zmod3_add_three (i : ZMod 3) : i + 3 = i :=
  (by decide : ∀ i : ZMod 3, i + 3 = i) i
@[simp] theorem zmod3_one_add (i : ZMod 3) : 1 + i = i + 1 := by abel
@[simp] theorem zmod3_two_add (i : ZMod 3) : 2 + i = i + 2 := by abel
@[simp] theorem zmod3_add_two_add_one (i : ZMod 3) : i + 2 + 1 = i :=
  (by decide : ∀ i : ZMod 3, i + 2 + 1 = i) i
@[simp] theorem zmod3_add_one_add_one (i : ZMod 3) : i + 1 + 1 = i + 2 := by ring
@[simp] theorem zmod3_add_one_add_two (i : ZMod 3) : i + 1 + 2 = i :=
  (by decide : ∀ i : ZMod 3, i + 1 + 2 = i) i
@[simp] theorem zmod3_add_two_add_two (i : ZMod 3) : i + 2 + 2 = i + 1 :=
  (by decide : ∀ i : ZMod 3, i + 2 + 2 = i + 1) i
abbrev MidpointVertex := K.Vertex ⊕ K.Edge
noncomputable def midpointCornerFace (t : K.Face) (i : ZMod 3) :
    Finset K.MidpointVertex :=
  {Sum.inl (K.faceVertex t i), Sum.inr (K.faceEdge t i),
    Sum.inr (K.faceEdge t (i + 2))}
noncomputable def midpointCentralFace (t : K.Face) : Finset K.MidpointVertex :=
  Finset.univ.image (fun i : ZMod 3 => Sum.inr (K.faceEdge t i))
noncomputable def midpointFacesOver (t : K.Face) : Finset (Finset K.MidpointVertex) :=
  (Finset.univ.image (K.midpointCornerFace t)) ∪ {K.midpointCentralFace t}
noncomputable def midpointFaces : Finset (Finset K.MidpointVertex) :=
  K.faces.attach.biUnion K.midpointFacesOver
theorem faceEdge_ne_add_two (t : K.Face) (i : ZMod 3) :
    K.faceEdge t i ≠ K.faceEdge t (i + 2) := by
  intro h
  apply K.faceEdge_ne_next t (i + 2)
  have hcycle : i + 2 + 1 = i :=
    (by decide : ∀ i : ZMod 3, i + 2 + 1 = i) i
  rw [hcycle]
  exact h.symm
theorem faceEdge_injective (t : K.Face) : Function.Injective (K.faceEdge t) := by
  intro i j hij
  by_contra hne
  have hcases : j = i + 1 ∨ j = i + 2 := by
    rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with
      h | h | h
    · exact (hne h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hcases with rfl | rfl
  · exact K.faceEdge_ne_next t i hij
  · exact K.faceEdge_ne_add_two t i hij
theorem midpointCornerFace_card (t : K.Face) (i : ZMod 3) :
    (K.midpointCornerFace t i).card = 3 := by
  simp [midpointCornerFace, K.faceEdge_ne_add_two t i]
theorem midpointCentralFace_card (t : K.Face) :
    (K.midpointCentralFace t).card = 3 := by
  rw [midpointCentralFace, Finset.card_image_iff.mpr]
  · decide
  · intro i _ j _ hij
    exact K.faceEdge_injective t (Sum.inr.inj hij)
theorem midpointFacesOver_card (t : K.Face) {s : Finset K.MidpointVertex}
    (hs : s ∈ K.midpointFacesOver t) : s.card = 3 := by
  rw [midpointFacesOver, Finset.mem_union] at hs
  rcases hs with hs | hs
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact K.midpointCornerFace_card t i
  · rw [Finset.mem_singleton.mp hs]
    exact K.midpointCentralFace_card t
noncomputable abbrev midpointComplex : IntrinsicTwoComplex where
  Vertex := K.MidpointVertex
  faces := K.midpointFaces
  faces_card := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp hs
    exact K.midpointFacesOver_card t hst
@[simp] theorem midpointComplex_faces : K.midpointComplex.faces = K.midpointFaces := rfl
theorem exists_parentFace_of_mem_midpointFaces
    {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFaces) :
    ∃ t : K.Face, s ∈ K.midpointFacesOver t := by
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp hs
  exact ⟨t, hst⟩
noncomputable def midpointParentFace (s : K.midpointComplex.Face) : K.Face :=
  Classical.choose (K.exists_parentFace_of_mem_midpointFaces s.2)
theorem midpointFace_mem_parent (s : K.midpointComplex.Face) :
    s.1 ∈ K.midpointFacesOver (K.midpointParentFace s) :=
  Classical.choose_spec (K.exists_parentFace_of_mem_midpointFaces s.2)
noncomputable def midpointPosition : K.MidpointVertex → (K.Vertex → ℝ)
  | Sum.inl v => Pi.single v 1
  | Sum.inr e => fun v => if v ∈ e.1 then (2 : ℝ)⁻¹ else 0
@[simp] theorem midpointPosition_old (v : K.Vertex) :
    K.midpointPosition (Sum.inl v) = Pi.single v 1 := rfl
@[simp] theorem midpointPosition_edge_apply (e : K.Edge) (v : K.Vertex) :
    K.midpointPosition (Sum.inr e) v = if v ∈ e.1 then (2 : ℝ)⁻¹ else 0 := rfl
theorem midpointPosition_nonneg (w : K.MidpointVertex) (u : K.Vertex) :
    0 ≤ K.midpointPosition w u := by
  rcases w with v | e
  · by_cases h : u = v
    · subst u
      simp [midpointPosition]
    · simp [midpointPosition, h]
  · simp only [midpointPosition]
    split_ifs <;> norm_num
theorem sum_midpointPosition (w : K.MidpointVertex) :
    ∑ v, K.midpointPosition w v = 1 := by
  rcases w with v | e
  · simp [midpointPosition]
  · simp [midpointPosition, K.card_of_mem_edges e.2]
noncomputable def midpointEvalAffine :
    (K.MidpointVertex → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ) :=
  (∑ w, (LinearMap.proj w).smulRight (K.midpointPosition w)).toAffineMap
@[simp] theorem midpointEvalAffine_apply (x : K.MidpointVertex → ℝ) :
    K.midpointEvalAffine x = ∑ w, x w • K.midpointPosition w := by
  simp [midpointEvalAffine]
theorem midpointEvalAffine_eq_sum_of_support {x : K.MidpointVertex → ℝ}
    {s : Finset K.MidpointVertex} (hsupp : ∀ w ∉ s, x w = 0) :
    K.midpointEvalAffine x = ∑ w ∈ s, x w • K.midpointPosition w := by
  rw [K.midpointEvalAffine_apply]
  exact (Finset.sum_subset (Finset.subset_univ s)
    (fun w _ hw => by rw [hsupp w hw, zero_smul])).symm
theorem sum_eq_sum_of_midpointSupport {x : K.MidpointVertex → ℝ}
    {s : Finset K.MidpointVertex} (hsupp : ∀ w ∉ s, x w = 0) :
    ∑ w, x w = ∑ w ∈ s, x w :=
  (Finset.sum_subset (Finset.subset_univ s) (fun w _ hw => hsupp w hw)).symm
theorem exists_faceVertex_eq_of_mem (t : K.Face) {v : K.Vertex} (hv : v ∈ t.1) :
    ∃ i : ZMod 3, K.faceVertex t i = v := by
  let j : Fin 3 := (K.faceVertexEquiv t).symm ⟨v, hv⟩
  let i : ZMod 3 := ZMod.finEquiv 3 j
  refine ⟨i, ?_⟩
  simp [faceVertex, i, j]
theorem midpointCentralFace_eq (t : K.Face) (i : ZMod 3) :
    K.midpointCentralFace t =
      {Sum.inr (K.faceEdge t i), Sum.inr (K.faceEdge t (i + 1)),
        Sum.inr (K.faceEdge t (i + 2))} := by
  rw [midpointCentralFace]
  have hu : (Finset.univ : Finset (ZMod 3)) = {i, i + 1, i + 2} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j
  rw [hu]
  simp
theorem midpointEval_corner_self
    (t : K.Face) (i : ZMod 3) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCornerFace t i, x w = 0) :
    K.midpointEvalAffine x (K.faceVertex t i) =
      x (Sum.inl (K.faceVertex t i)) +
        (x (Sum.inr (K.faceEdge t i)) + x (Sum.inr (K.faceEdge t (i + 2)))) / 2 := by
  rw [K.midpointEvalAffine_eq_sum_of_support hx]
  simp [midpointCornerFace, midpointPosition, K.faceVertex_ne_next t i,
    K.faceVertex_ne_add_two t i, K.faceEdge_ne_add_two t i]
  ring
theorem midpointEval_corner_next
    (t : K.Face) (i : ZMod 3) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCornerFace t i, x w = 0) :
    K.midpointEvalAffine x (K.faceVertex t (i + 1)) =
      x (Sum.inr (K.faceEdge t i)) / 2 := by
  have h12 : K.faceVertex t (i + 1) ≠ K.faceVertex t (i + 2) := by
    simpa only [add_assoc, one_add_one_eq_two] using K.faceVertex_ne_next t (i + 1)
  have h10 : K.faceVertex t (i + 1) ≠ K.faceVertex t i :=
    (K.faceVertex_ne_next t i).symm
  rw [K.midpointEvalAffine_eq_sum_of_support hx]
  simp [midpointCornerFace, midpointPosition, K.faceEdge_ne_add_two t i,
    h12, h10]
  ring
theorem midpointEval_corner_prev
    (t : K.Face) (i : ZMod 3) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCornerFace t i, x w = 0) :
    K.midpointEvalAffine x (K.faceVertex t (i + 2)) =
      x (Sum.inr (K.faceEdge t (i + 2))) / 2 := by
  have h20 : K.faceVertex t (i + 2) ≠ K.faceVertex t i :=
    (K.faceVertex_ne_add_two t i).symm
  have h21 : K.faceVertex t (i + 2) ≠ K.faceVertex t (i + 1) := by
    simpa only [add_assoc, one_add_one_eq_two] using (K.faceVertex_ne_next t (i + 1)).symm
  rw [K.midpointEvalAffine_eq_sum_of_support hx]
  simp [midpointCornerFace, midpointPosition, K.faceEdge_ne_add_two t i, h20, h21]
  ring
theorem midpointEval_central_coord
    (t : K.Face) (i : ZMod 3) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCentralFace t, x w = 0) :
    K.midpointEvalAffine x (K.faceVertex t i) =
      (x (Sum.inr (K.faceEdge t i)) +
        x (Sum.inr (K.faceEdge t (i + 2)))) / 2 := by
  have h12 : K.faceVertex t (i + 1) ≠ K.faceVertex t (i + 2) := by
    simpa only [add_assoc, one_add_one_eq_two] using K.faceVertex_ne_next t (i + 1)
  have he01 : K.faceEdge t i ≠ K.faceEdge t (i + 1) := K.faceEdge_ne_next t i
  have he02 : K.faceEdge t i ≠ K.faceEdge t (i + 2) := K.faceEdge_ne_add_two t i
  have he12 : K.faceEdge t (i + 1) ≠ K.faceEdge t (i + 2) := by
    simpa only [add_assoc, one_add_one_eq_two] using K.faceEdge_ne_next t (i + 1)
  rw [K.midpointEvalAffine_eq_sum_of_support hx, K.midpointCentralFace_eq t i]
  simp [midpointPosition, he01, he02, he12, K.faceVertex_ne_next t i,
    K.faceVertex_ne_add_two t i]
  ring
noncomputable def midpointRecoverOld (p : K.Vertex → ℝ) (v : K.Vertex) : ℝ :=
  max (2 * p v - 1) 0
noncomputable def midpointRecoverEdge (p : K.Vertex → ℝ) (e : K.Edge) : ℝ :=
  max 0 (min (2 * p (K.edgeFirst e))
    (min (2 * p (K.edgeSecond e))
      (2 * (p (K.edgeFirst e) + p (K.edgeSecond e)) - 1)))
noncomputable def midpointRecover (p : K.Vertex → ℝ) : K.MidpointVertex → ℝ
  | Sum.inl v => K.midpointRecoverOld p v
  | Sum.inr e => K.midpointRecoverEdge p e
theorem midpointRecoverEdge_faceEdge (p : K.Vertex → ℝ) (t : K.Face) (i : ZMod 3) :
    K.midpointRecoverEdge p (K.faceEdge t i) =
      max 0 (min (2 * p (K.faceVertex t i))
        (min (2 * p (K.faceVertex t (i + 1)))
          (2 * (p (K.faceVertex t i) + p (K.faceVertex t (i + 1))) - 1))) := by
  rcases K.faceEdge_endpoint_order t i with h | h
  · simp [midpointRecoverEdge, h.1, h.2]
  · simp only [midpointRecoverEdge, h.1, h.2]
    congr 1
    ac_rfl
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
theorem midpointPosition_support_of_mem_face
    (t : K.Face) {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFacesOver t)
    {w : K.MidpointVertex} (hw : w ∈ s) {v : K.Vertex} (hv : v ∉ t.1) :
    K.midpointPosition w v = 0 := by
  rw [midpointFacesOver, Finset.mem_union] at hs
  rcases hs with hs | hs
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    simp only [midpointCornerFace, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Pi.single_eq_of_ne (fun h => hv (by rw [h]; exact K.faceVertex_mem t i)) 1
    · have hvi : v ≠ K.faceVertex t i :=
        fun h => hv (by rw [h]; exact K.faceVertex_mem t i)
      have hvj : v ≠ K.faceVertex t (i + 1) :=
        fun h => hv (by rw [h]; exact K.faceVertex_mem t (i + 1))
      simp [midpointPosition, hvi, hvj]
    · have hvi : v ≠ K.faceVertex t (i + 2) :=
        fun h => hv (by rw [h]; exact K.faceVertex_mem t (i + 2))
      have hvj : v ≠ K.faceVertex t (i + 2 + 1) :=
        fun h => hv (by rw [h]; exact K.faceVertex_mem t (i + 2 + 1))
      have hv0 : v ≠ K.faceVertex t i :=
        fun h => hv (by rw [h]; exact K.faceVertex_mem t i)
      simp [midpointPosition, hvi, hv0]
  · rw [Finset.mem_singleton.mp hs] at hw
    rw [midpointCentralFace] at hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    have hvi : v ≠ K.faceVertex t i :=
      fun h => hv (by rw [h]; exact K.faceVertex_mem t i)
    have hvj : v ≠ K.faceVertex t (i + 1) :=
      fun h => hv (by rw [h]; exact K.faceVertex_mem t (i + 1))
    simp [midpointPosition, hvi, hvj]
theorem midpointEvalAffine_support
    (t : K.Face) {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFacesOver t)
    {x : K.MidpointVertex → ℝ} (hxs : ∀ w ∉ s, x w = 0) {v : K.Vertex}
    (hv : v ∉ t.1) :
    K.midpointEvalAffine x v = 0 := by
  classical
  rw [K.midpointEvalAffine_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : w ∈ s
  · rw [Pi.smul_apply, K.midpointPosition_support_of_mem_face t hs hw hv, smul_zero]
  · rw [hxs w hw, zero_smul]
    rfl
theorem exists_midpointPosition_pos_of_mem_parent
    (t : K.Face) {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFacesOver t)
    {v : K.Vertex} (hv : v ∈ t.1) :
    ∃ w ∈ s, 0 < K.midpointPosition w v := by
  obtain ⟨j, rfl⟩ := K.exists_faceVertex_eq_of_mem t hv
  rw [midpointFacesOver, Finset.mem_union] at hs
  rcases hs with hcorner | hcentral
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hcorner
    rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with
      hji | hji | hji
    · subst j
      refine ⟨Sum.inl (K.faceVertex t i), ?_, ?_⟩
      · simp [midpointCornerFace]
      · simp [midpointPosition]
    · subst j
      refine ⟨Sum.inr (K.faceEdge t i), ?_, ?_⟩
      · simp [midpointCornerFace]
      · simp [midpointPosition]
    · subst j
      refine ⟨Sum.inr (K.faceEdge t (i + 2)), ?_, ?_⟩
      · simp [midpointCornerFace]
      · simp [midpointPosition]
  · rw [Finset.mem_singleton.mp hcentral]
    refine ⟨Sum.inr (K.faceEdge t j), ?_, ?_⟩
    · simp [midpointCentralFace]
    · simp [midpointPosition]
theorem midpointEvalAffine_pos_on_parent
    (t : K.Face) {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFacesOver t)
    {x : K.MidpointVertex → ℝ} (hxs : ∀ w ∉ s, x w = 0)
    (hx0 : ∀ w, 0 ≤ x w) (hxpos : ∀ w ∈ s, 0 < x w)
    {v : K.Vertex} (hv : v ∈ t.1) :
    0 < K.midpointEvalAffine x v := by
  obtain ⟨w, hws, hwpos⟩ := K.exists_midpointPosition_pos_of_mem_parent t hs hv
  rw [K.midpointEvalAffine_eq_sum_of_support hxs, Finset.sum_apply]
  apply Finset.sum_pos'
  · intro q hq
    exact mul_nonneg (hx0 q) (K.midpointPosition_nonneg q v)
  · exact ⟨w, hws, mul_pos (hxpos w hws) hwpos⟩
theorem midpointFacesOver_parent_unique
    {t u : K.Face} {s : Finset K.MidpointVertex}
    (hst : s ∈ K.midpointFacesOver t)
    (hsu : s ∈ K.midpointFacesOver u) :
    t = u := by
  let x : K.MidpointVertex → ℝ :=
    fun w ↦ if w ∈ s then 1 else 0
  have hxs : ∀ w ∉ s, x w = 0 := by
    intro w hw
    simp [x, hw]
  have hx0 : ∀ w, 0 ≤ x w := by
    intro w
    simp only [x]
    split_ifs <;> norm_num
  have hxpos : ∀ w ∈ s, 0 < x w := by
    intro w hw
    simp [x, hw]
  apply Subtype.ext
  apply Finset.Subset.antisymm
  · intro v hvt
    by_contra hvu
    have hpos :=
      K.midpointEvalAffine_pos_on_parent t hst hxs hx0 hxpos hvt
    have hzero :=
      K.midpointEvalAffine_support u hsu hxs hvu
    rw [hzero] at hpos
    exact (lt_irrefl 0 hpos)
  · intro v hvu
    by_contra hvt
    have hpos :=
      K.midpointEvalAffine_pos_on_parent u hsu hxs hx0 hxpos hvu
    have hzero :=
      K.midpointEvalAffine_support t hst hxs hvt
    rw [hzero] at hpos
    exact (lt_irrefl 0 hpos)
theorem midpointFacesOver_mixed_edge_card_le_one
    (t : K.Face) (v : K.Vertex) (e : K.Edge) :
    ((K.midpointFacesOver t).filter fun s ↦
      ({Sum.inl v, Sum.inr e} : Finset K.MidpointVertex) ⊆ s).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  obtain ⟨haOver, haEdge⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbOver, hbEdge⟩ := Finset.mem_filter.mp hb
  rw [midpointFacesOver, Finset.mem_union] at haOver hbOver
  rcases haOver with haCorner | haCentral
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haCorner
    rcases hbOver with hbCorner | hbCentral
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbCorner
      have hvi :
          v = K.faceVertex t i := by
        have hv := haEdge
          (Finset.mem_insert_self (Sum.inl v) {Sum.inr e})
        simpa [midpointCornerFace] using hv
      have hvj :
          v = K.faceVertex t j := by
        have hv := hbEdge
          (Finset.mem_insert_self (Sum.inl v) {Sum.inr e})
        simpa [midpointCornerFace] using hv
      have hij : i = j :=
        K.faceVertex_injective t (hvi.symm.trans hvj)
      rw [hij]
    · rw [Finset.mem_singleton.mp hbCentral] at hbEdge
      have hv := hbEdge
        (Finset.mem_insert_self (Sum.inl v) {Sum.inr e})
      simp [midpointCentralFace] at hv
  · rw [Finset.mem_singleton.mp haCentral] at haEdge
    have hv := haEdge
      (Finset.mem_insert_self (Sum.inl v) {Sum.inr e})
    simp [midpointCentralFace] at hv
theorem edge_subset_parent_of_midpoint_mem
    (t : K.Face) {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFacesOver t)
    (e : K.Edge) (he : Sum.inr e ∈ s) :
    e.1 ⊆ t.1 := by
  rw [midpointFacesOver, Finset.mem_union] at hs
  rcases hs with hcorner | hcentral
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hcorner
    simp only [midpointCornerFace, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he
    · exact (Sum.inr_ne_inl he).elim
    · rw [Sum.inr.inj he]
      exact K.faceEdge_subset_face t i
    · rw [Sum.inr.inj he]
      exact K.faceEdge_subset_face t (i + 2)
  · rw [Finset.mem_singleton.mp hcentral, midpointCentralFace] at he
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp he
    rw [← Sum.inr.inj he]
    exact K.faceEdge_subset_face t i
theorem oldVertex_eq_of_mem_midpointFace
    (t : K.Face) {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFacesOver t)
    {v w : K.Vertex} (hv : Sum.inl v ∈ s) (hw : Sum.inl w ∈ s) :
    v = w := by
  rw [midpointFacesOver, Finset.mem_union] at hs
  rcases hs with hcorner | hcentral
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hcorner
    have hv' : v = K.faceVertex t i := by
      simpa [midpointCornerFace] using hv
    have hw' : w = K.faceVertex t i := by
      simpa [midpointCornerFace] using hw
    exact hv'.trans hw'.symm
  · rw [Finset.mem_singleton.mp hcentral, midpointCentralFace] at hv
    simp at hv
theorem faceEdge_union_eq_face_of_ne
    (t : K.Face) {i j : ZMod 3} (hij : i ≠ j) :
    (K.faceEdge t i).1 ∪ (K.faceEdge t j).1 = t.1 := by
  rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with
    h | h | h
  · exact (hij h.symm).elim
  · subst j
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (K.faceEdge_subset_face t i)
        (K.faceEdge_subset_face t (i + 1))
    · intro v hv
      obtain ⟨k, rfl⟩ := K.exists_faceVertex_eq_of_mem t hv
      rcases (by decide :
          ∀ i k : ZMod 3, k = i ∨ k = i + 1 ∨ k = i + 2) i k with
        rfl | rfl | rfl <;> simp []
  · subst j
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (K.faceEdge_subset_face t i)
        (K.faceEdge_subset_face t (i + 2))
    · intro v hv
      obtain ⟨k, rfl⟩ := K.exists_faceVertex_eq_of_mem t hv
      rcases (by decide :
          ∀ i k : ZMod 3, k = i ∨ k = i + 1 ∨ k = i + 2) i k with
        rfl | rfl | rfl <;> simp []
theorem face_eq_of_two_edges_subset
    {t u : K.Face} {e d : K.Edge} (hed : e ≠ d)
    (het : e.1 ⊆ t.1) (hdt : d.1 ⊆ t.1)
    (heu : e.1 ⊆ u.1) (hdu : d.1 ⊆ u.1) :
    t = u := by
  obtain ⟨i, hi⟩ := K.exists_faceEdge_eq_of_subset t e het
  obtain ⟨j, hj⟩ := K.exists_faceEdge_eq_of_subset t d hdt
  obtain ⟨k, hk⟩ := K.exists_faceEdge_eq_of_subset u e heu
  obtain ⟨l, hl⟩ := K.exists_faceEdge_eq_of_subset u d hdu
  have hij : i ≠ j := by
    intro h
    apply hed
    rw [← hi, ← hj, h]
  have hkl : k ≠ l := by
    intro h
    apply hed
    rw [← hk, ← hl, h]
  apply Subtype.ext
  calc
    t.1 = (K.faceEdge t i).1 ∪ (K.faceEdge t j).1 :=
      (K.faceEdge_union_eq_face_of_ne t hij).symm
    _ = e.1 ∪ d.1 := by rw [hi, hj]
    _ = (K.faceEdge u k).1 ∪ (K.faceEdge u l).1 := by rw [hk, hl]
    _ = u.1 := K.faceEdge_union_eq_face_of_ne u hkl
theorem midpointCornerFace_eq_of_two_midpoints_mem
    (t : K.Face) {i j : ZMod 3} {e d : K.Edge} (hed : e ≠ d)
    (hei : Sum.inr e ∈ K.midpointCornerFace t i)
    (hdi : Sum.inr d ∈ K.midpointCornerFace t i)
    (hej : Sum.inr e ∈ K.midpointCornerFace t j)
    (hdj : Sum.inr d ∈ K.midpointCornerFace t j) :
    K.midpointCornerFace t i = K.midpointCornerFace t j := by
  have hei' :
      e = K.faceEdge t i ∨ e = K.faceEdge t (i + 2) := by
    simpa [midpointCornerFace] using hei
  have hdi' :
      d = K.faceEdge t i ∨ d = K.faceEdge t (i + 2) := by
    simpa [midpointCornerFace] using hdi
  have hej' :
      e = K.faceEdge t j ∨ e = K.faceEdge t (j + 2) := by
    simpa [midpointCornerFace] using hej
  have hdj' :
      d = K.faceEdge t j ∨ d = K.faceEdge t (j + 2) := by
    simpa [midpointCornerFace] using hdj
  have hi :
      (e = K.faceEdge t i ∧ d = K.faceEdge t (i + 2)) ∨
        (e = K.faceEdge t (i + 2) ∧ d = K.faceEdge t i) := by
    rcases hei' with hei' | hei' <;> rcases hdi' with hdi' | hdi'
    · exact (hed (hei'.trans hdi'.symm)).elim
    · exact Or.inl ⟨hei', hdi'⟩
    · exact Or.inr ⟨hei', hdi'⟩
    · exact (hed (hei'.trans hdi'.symm)).elim
  have hj :
      (e = K.faceEdge t j ∧ d = K.faceEdge t (j + 2)) ∨
        (e = K.faceEdge t (j + 2) ∧ d = K.faceEdge t j) := by
    rcases hej' with hej' | hej' <;> rcases hdj' with hdj' | hdj'
    · exact (hed (hej'.trans hdj'.symm)).elim
    · exact Or.inl ⟨hej', hdj'⟩
    · exact Or.inr ⟨hej', hdj'⟩
    · exact (hed (hej'.trans hdj'.symm)).elim
  have hswap :
      ∀ a b : ZMod 3, a = b + 2 → a + 2 = b → False := by decide
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · have hij : i = j :=
      K.faceEdge_injective t (hi.1.symm.trans hj.1)
    rw [hij]
  · have h₁ : i = j + 2 :=
      K.faceEdge_injective t (hi.1.symm.trans hj.1)
    have h₂ : i + 2 = j :=
      K.faceEdge_injective t (hi.2.symm.trans hj.2)
    exact (hswap i j h₁ h₂).elim
  · have h₁ : j = i + 2 :=
      K.faceEdge_injective t (hj.1.symm.trans hi.1)
    have h₂ : j + 2 = i :=
      K.faceEdge_injective t (hj.2.symm.trans hi.2)
    exact (hswap j i h₁ h₂).elim
  · have hij : i + 2 = j + 2 :=
      K.faceEdge_injective t (hi.1.symm.trans hj.1)
    have : i = j := add_right_cancel hij
    rw [this]
theorem midpointCornerFaces_pair_card_le_one
    (t : K.Face) (e d : K.Edge) (hed : e ≠ d) :
    ((Finset.univ.image (K.midpointCornerFace t)).filter fun s ↦
      ({Sum.inr e, Sum.inr d} : Finset K.MidpointVertex) ⊆ s).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  obtain ⟨haCorner, haEdge⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbCorner, hbEdge⟩ := Finset.mem_filter.mp hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haCorner
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hbCorner
  apply K.midpointCornerFace_eq_of_two_midpoints_mem t hed
  · exact haEdge (by simp)
  · exact haEdge (by simp)
  · exact hbEdge (by simp)
  · exact hbEdge (by simp)
theorem midpointFacesOver_midpoint_edge_card_le_two
    (t : K.Face) (e d : K.Edge) (hed : e ≠ d) :
    ((K.midpointFacesOver t).filter fun s ↦
      ({Sum.inr e, Sum.inr d} : Finset K.MidpointVertex) ⊆ s).card ≤ 2 := by
  rw [midpointFacesOver, Finset.filter_union]
  refine (Finset.card_union_le _ _).trans ?_
  have hcorner := K.midpointCornerFaces_pair_card_le_one t e d hed
  have hcentral :
      (({K.midpointCentralFace t} : Finset (Finset K.MidpointVertex)).filter fun s ↦
        ({Sum.inr e, Sum.inr d} : Finset K.MidpointVertex) ⊆ s).card ≤ 1 := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega
theorem midpoint_mixed_edge_valence
    (hK : K.HasSurfaceEdgeValence) (v : K.Vertex) (e : K.Edge) :
    (K.midpointComplex.faces.filter fun s ↦
      ({Sum.inl v, Sum.inr e} : Finset K.MidpointVertex) ⊆ s).card ≤ 2 := by
  let I := K.midpointComplex.faces.filter fun s ↦
    ({Sum.inl v, Sum.inr e} : Finset K.MidpointVertex) ⊆ s
  let P := K.faces.filter fun t ↦ e.1 ⊆ t
  let parentMap : I → P := fun s ↦ by
    let sf : K.midpointComplex.Face :=
      ⟨s.1, (Finset.mem_filter.mp s.2).1⟩
    refine ⟨K.midpointParentFace sf, Finset.mem_filter.mpr ⟨
      (K.midpointParentFace sf).2, ?_⟩⟩
    exact K.edge_subset_parent_of_midpoint_mem
      (K.midpointParentFace sf) (K.midpointFace_mem_parent sf) e
      ((Finset.mem_filter.mp s.2).2 (by simp))
  have hinj : Function.Injective parentMap := by
    intro a b hab
    have hparent :
        K.midpointParentFace
            (⟨a.1, (Finset.mem_filter.mp a.2).1⟩ : K.midpointComplex.Face) =
          K.midpointParentFace
            (⟨b.1, (Finset.mem_filter.mp b.2).1⟩ : K.midpointComplex.Face) :=
      by
        have hparent := congrArg Subtype.val hab
        apply Subtype.ext
        simpa only [parentMap] using hparent
    apply Subtype.ext
    apply Finset.card_le_one_iff.mp
      (K.midpointFacesOver_mixed_edge_card_le_one
        (K.midpointParentFace
          (⟨a.1, (Finset.mem_filter.mp a.2).1⟩ : K.midpointComplex.Face)) v e)
    · exact Finset.mem_filter.mpr ⟨
        K.midpointFace_mem_parent
          (⟨a.1, (Finset.mem_filter.mp a.2).1⟩ : K.midpointComplex.Face),
        (Finset.mem_filter.mp a.2).2⟩
    · exact Finset.mem_filter.mpr ⟨by
        rw [hparent]
        exact K.midpointFace_mem_parent
          (⟨b.1, (Finset.mem_filter.mp b.2).1⟩ : K.midpointComplex.Face),
        (Finset.mem_filter.mp b.2).2⟩
  change I.card ≤ 2
  exact (Finset.card_le_card_of_injective hinj).trans (hK e.1 e.2)
theorem midpoint_mixed_edge_valence_of_eq
    (hK : K.HasSurfaceEdgeValence) (v : K.Vertex) (e : K.Edge)
    (q : Finset K.MidpointVertex)
    (hq : q = {Sum.inl v, Sum.inr e}) :
    (K.midpointComplex.faces.filter fun s ↦ q ⊆ s).card ≤ 2 := by
  subst q
  exact K.midpoint_mixed_edge_valence hK v e
theorem midpoint_midpoint_edge_valence
    (e d : K.Edge) (hed : e ≠ d) :
    (K.midpointComplex.faces.filter fun s ↦
      ({Sum.inr e, Sum.inr d} : Finset K.MidpointVertex) ⊆ s).card ≤ 2 := by
  let I := K.midpointComplex.faces.filter fun s ↦
    ({Sum.inr e, Sum.inr d} : Finset K.MidpointVertex) ⊆ s
  by_cases hI : I.Nonempty
  · obtain ⟨s, hs⟩ := hI
    let sf : K.midpointComplex.Face :=
      ⟨s, (Finset.mem_filter.mp hs).1⟩
    let t := K.midpointParentFace sf
    let J := (K.midpointFacesOver t).filter fun q ↦
      ({Sum.inr e, Sum.inr d} : Finset K.MidpointVertex) ⊆ q
    have heT : e.1 ⊆ t.1 :=
      K.edge_subset_parent_of_midpoint_mem t (K.midpointFace_mem_parent sf) e
        ((Finset.mem_filter.mp hs).2 (by simp))
    have hdT : d.1 ⊆ t.1 :=
      K.edge_subset_parent_of_midpoint_mem t (K.midpointFace_mem_parent sf) d
        ((Finset.mem_filter.mp hs).2 (by simp))
    have hsub : I ⊆ J := by
      intro q hq
      let qf : K.midpointComplex.Face :=
        ⟨q, (Finset.mem_filter.mp hq).1⟩
      let u := K.midpointParentFace qf
      have heU : e.1 ⊆ u.1 :=
        K.edge_subset_parent_of_midpoint_mem u (K.midpointFace_mem_parent qf) e
          ((Finset.mem_filter.mp hq).2 (by simp))
      have hdU : d.1 ⊆ u.1 :=
        K.edge_subset_parent_of_midpoint_mem u (K.midpointFace_mem_parent qf) d
          ((Finset.mem_filter.mp hq).2 (by simp))
      have htu : t = u :=
        K.face_eq_of_two_edges_subset hed heT hdT heU hdU
      exact Finset.mem_filter.mpr ⟨by
        rw [htu]
        exact K.midpointFace_mem_parent qf,
        (Finset.mem_filter.mp hq).2⟩
    change I.card ≤ 2
    exact (Finset.card_le_card hsub).trans
      (K.midpointFacesOver_midpoint_edge_card_le_two t e d hed)
  · have hEmpty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    change I.card ≤ 2
    simp [hEmpty]
theorem hasSurfaceEdgeValence_midpointComplex
    (hK : K.HasSurfaceEdgeValence) :
    K.midpointComplex.HasSurfaceEdgeValence := by
  intro q hq
  obtain ⟨a, b, hab, rfl⟩ :=
    Finset.card_eq_two.mp (K.midpointComplex.card_of_mem_edges hq)
  rcases a with v | e <;> rcases b with w | d
  · obtain ⟨s, hs, hsub⟩ :=
      K.midpointComplex.exists_face_of_mem_edges hq
    let sf : K.midpointComplex.Face := ⟨s, hs⟩
    have hvw : v = w :=
      K.oldVertex_eq_of_mem_midpointFace
        (K.midpointParentFace sf) (K.midpointFace_mem_parent sf)
        (hsub (by simp)) (hsub (by simp))
    exact (hab (congrArg Sum.inl hvw)).elim
  · exact K.midpoint_mixed_edge_valence hK v d
  · exact K.midpoint_mixed_edge_valence_of_eq hK w e _
      (Finset.pair_comm _ _)
  · exact K.midpoint_midpoint_edge_valence e d fun hed ↦
      hab (congrArg Sum.inr hed)
theorem midpointRecoverOld_corner
    (t : K.Face) (i : ZMod 3) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCornerFace t i, x w = 0)
    (hx0 : ∀ w, 0 ≤ x w) (hx1 : ∑ w, x w = 1) (v : K.Vertex) :
    K.midpointRecoverOld (K.midpointEvalAffine x) v = x (Sum.inl v) := by
  have hsum : x (Sum.inl (K.faceVertex t i)) +
      x (Sum.inr (K.faceEdge t i)) + x (Sum.inr (K.faceEdge t (i + 2))) = 1 := by
    rw [K.sum_eq_sum_of_midpointSupport hx] at hx1
    simpa [midpointCornerFace, K.faceEdge_ne_add_two t i, add_assoc] using hx1
  by_cases hv : v ∈ t.1
  · obtain ⟨j, rfl⟩ := K.exists_faceVertex_eq_of_mem t hv
    rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with
      h | h | h
    · subst j
      unfold midpointRecoverOld
      rw [K.midpointEval_corner_self t i hx]
      have heq : 2 * (x (Sum.inl (K.faceVertex t i)) +
          (x (Sum.inr (K.faceEdge t i)) +
            x (Sum.inr (K.faceEdge t (i + 2)))) / 2) - 1 =
          x (Sum.inl (K.faceVertex t i)) := by linarith
      rw [heq, max_eq_left (hx0 _)]
    · subst j
      unfold midpointRecoverOld
      rw [K.midpointEval_corner_next t i hx]
      have hle : x (Sum.inr (K.faceEdge t i)) ≤ 1 := by
        linarith [hx0 (Sum.inl (K.faceVertex t i)),
          hx0 (Sum.inr (K.faceEdge t (i + 2)))]
      rw [max_eq_right (by linarith)]
      exact (hx (Sum.inl (K.faceVertex t (i + 1))) (by
        simp [midpointCornerFace, (K.faceVertex_ne_next t i).symm])).symm
    · subst j
      unfold midpointRecoverOld
      rw [K.midpointEval_corner_prev t i hx]
      have hle : x (Sum.inr (K.faceEdge t (i + 2))) ≤ 1 := by
        linarith [hx0 (Sum.inl (K.faceVertex t i)),
          hx0 (Sum.inr (K.faceEdge t i))]
      rw [max_eq_right (by linarith)]
      exact (hx (Sum.inl (K.faceVertex t (i + 2))) (by
        simp [midpointCornerFace, (K.faceVertex_ne_add_two t i).symm])).symm
  · have hface : K.midpointCornerFace t i ∈ K.midpointFacesOver t := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hp : K.midpointEvalAffine x v = 0 :=
      K.midpointEvalAffine_support t hface hx hv
    unfold midpointRecoverOld
    rw [hp]
    simp only [mul_zero, zero_sub, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    have hvi : v ≠ K.faceVertex t i :=
      fun h => hv (by rw [h]; exact K.faceVertex_mem t i)
    exact (hx (Sum.inl v) (by simp [midpointCornerFace, hvi])).symm
theorem midpointRecoverOld_central
    (t : K.Face) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCentralFace t, x w = 0)
    (hx0 : ∀ w, 0 ≤ x w) (hx1 : ∑ w, x w = 1) (v : K.Vertex) :
    K.midpointRecoverOld (K.midpointEvalAffine x) v = x (Sum.inl v) := by
  by_cases hv : v ∈ t.1
  · obtain ⟨i, rfl⟩ := K.exists_faceVertex_eq_of_mem t hv
    have hsum : x (Sum.inr (K.faceEdge t i)) +
        x (Sum.inr (K.faceEdge t (i + 1))) +
        x (Sum.inr (K.faceEdge t (i + 2))) = 1 := by
      rw [K.sum_eq_sum_of_midpointSupport hx] at hx1
      have he01 : K.faceEdge t i ≠ K.faceEdge t (i + 1) := K.faceEdge_ne_next t i
      have he02 : K.faceEdge t i ≠ K.faceEdge t (i + 2) := K.faceEdge_ne_add_two t i
      have he12 : K.faceEdge t (i + 1) ≠ K.faceEdge t (i + 2) := by
        simpa only [zmod3_add_one_add_one] using K.faceEdge_ne_next t (i + 1)
      simpa [K.midpointCentralFace_eq t i, he01, he02, he12, add_assoc] using hx1
    unfold midpointRecoverOld
    rw [K.midpointEval_central_coord t i hx]
    have hnonpos : 2 * ((x (Sum.inr (K.faceEdge t i)) +
        x (Sum.inr (K.faceEdge t (i + 2)))) / 2) - 1 ≤ 0 := by
      linarith [hx0 (Sum.inr (K.faceEdge t (i + 1)))]
    rw [max_eq_right hnonpos]
    exact (hx (Sum.inl (K.faceVertex t i)) (by simp [midpointCentralFace])).symm
  · have hface : K.midpointCentralFace t ∈ K.midpointFacesOver t :=
      Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hp : K.midpointEvalAffine x v = 0 :=
      K.midpointEvalAffine_support t hface hx hv
    unfold midpointRecoverOld
    rw [hp]
    simp only [mul_zero, zero_sub,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    exact (hx (Sum.inl v) (by simp [midpointCentralFace])).symm
theorem midpointRecoverEdge_corner
    (t : K.Face) (i : ZMod 3) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCornerFace t i, x w = 0)
    (hx0 : ∀ w, 0 ≤ x w) (hx1 : ∑ w, x w = 1) (e : K.Edge) :
    K.midpointRecoverEdge (K.midpointEvalAffine x) e = x (Sum.inr e) := by
  let A := x (Sum.inl (K.faceVertex t i))
  let B := x (Sum.inr (K.faceEdge t i))
  let C := x (Sum.inr (K.faceEdge t (i + 2)))
  have hsum : A + B + C = 1 := by
    rw [K.sum_eq_sum_of_midpointSupport hx] at hx1
    simpa [A, B, C, midpointCornerFace, K.faceEdge_ne_add_two t i, add_assoc] using hx1
  have hA0 : 0 ≤ A := hx0 _
  have hB0 : 0 ≤ B := hx0 _
  have hC0 : 0 ≤ C := hx0 _
  by_cases het : e.1 ⊆ t.1
  · obtain ⟨j, rfl⟩ := K.exists_faceEdge_eq_of_subset t e het
    rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with
      h | h | h
    · subst j
      rw [K.midpointRecoverEdge_faceEdge, K.midpointEval_corner_self t i hx,
        K.midpointEval_corner_next t i hx]
      have hpSelf : 2 * (A + (B + C) / 2) = 1 + A := by linarith
      have hthird : 2 * (A + (B + C) / 2 + B / 2) - 1 = A + B := by linarith
      change max 0 (min (2 * (A + (B + C) / 2))
        (min (2 * (B / 2))
          (2 * (A + (B + C) / 2 + B / 2) - 1))) = B
      rw [hpSelf, show 2 * (B / 2) = B by ring, hthird]
      have hinner : min B (A + B) = B := min_eq_left (by linarith)
      rw [hinner, min_eq_right (by linarith), max_eq_right hB0]
    · subst j
      rw [K.midpointRecoverEdge_faceEdge, K.midpointEval_corner_next t i hx]
      simp only [zmod3_add_one_add_one]
      rw [
        K.midpointEval_corner_prev t i hx]
      have hthird : 2 * (B / 2 + C / 2) - 1 = -A := by linarith
      rw [hthird]
      have hnonpos : min (2 * (B / 2)) (min (2 * (C / 2)) (-A)) ≤ 0 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (neg_nonpos.mpr hA0))
      rw [max_eq_left hnonpos]
      exact (hx (Sum.inr (K.faceEdge t (i + 1))) (by
        have h10 : K.faceEdge t (i + 1) ≠ K.faceEdge t i :=
          (K.faceEdge_ne_next t i).symm
        have h12 : K.faceEdge t (i + 1) ≠ K.faceEdge t (i + 2) := by
          simpa only [zmod3_add_one_add_one] using K.faceEdge_ne_next t (i + 1)
        simp [midpointCornerFace, h10, h12])).symm
    · subst j
      rw [K.midpointRecoverEdge_faceEdge, K.midpointEval_corner_prev t i hx]
      simp only [zmod3_add_two_add_one]
      rw [
        K.midpointEval_corner_self t i hx]
      have hpSelf : 2 * (A + (B + C) / 2) = 1 + A := by linarith
      have hthird : 2 * (C / 2 + (A + (B + C) / 2)) - 1 = A + C := by linarith
      change max 0 (min (2 * (C / 2))
        (min (2 * (A + (B + C) / 2))
          (2 * (C / 2 + (A + (B + C) / 2)) - 1))) = C
      rw [show 2 * (C / 2) = C by ring, hpSelf, hthird]
      have hinner : min (1 + A) (A + C) = A + C := min_eq_right (by linarith)
      rw [hinner, min_eq_left (by linarith), max_eq_right hC0]
  · have hnotmem : Sum.inr e ∉ K.midpointCornerFace t i := by
      simp only [midpointCornerFace, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨Sum.inr_ne_inl, ?_, ?_⟩
      · intro heq
        apply het
        rw [Sum.inr.inj heq]
        exact K.faceEdge_subset_face t i
      · intro heq
        apply het
        rw [Sum.inr.inj heq]
        exact K.faceEdge_subset_face t (i + 2)
    have hface : K.midpointCornerFace t i ∈ K.midpointFacesOver t := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hend : K.edgeFirst e ∉ t.1 ∨ K.edgeSecond e ∉ t.1 := by
      by_contra h
      simp only [not_or, not_not] at h
      apply het
      rw [K.edge_eq_pair]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact h.1
      · exact h.2
    rw [midpointRecoverEdge]
    rcases hend with hfirst | hsecond
    · rw [K.midpointEvalAffine_support t hface hx hfirst, mul_zero]
      have hle : min 0
          (min (2 * K.midpointEvalAffine x (K.edgeSecond e))
            (2 * (0 + K.midpointEvalAffine x (K.edgeSecond e)) - 1)) ≤ 0 :=
        min_le_left _ _
      rw [max_eq_left hle]
      exact (hx (Sum.inr e) hnotmem).symm
    · rw [K.midpointEvalAffine_support t hface hx hsecond, mul_zero]
      have hle : min 0
          (2 * (K.midpointEvalAffine x (K.edgeFirst e) + 0) - 1) ≤ 0 := min_le_left _ _
      have hle' : min (2 * K.midpointEvalAffine x (K.edgeFirst e))
          (min 0 (2 * (K.midpointEvalAffine x (K.edgeFirst e) + 0) - 1)) ≤ 0 :=
        (min_le_right _ _).trans hle
      rw [max_eq_left hle']
      exact (hx (Sum.inr e) hnotmem).symm
theorem midpointRecoverEdge_central
    (t : K.Face) {x : K.MidpointVertex → ℝ}
    (hx : ∀ w ∉ K.midpointCentralFace t, x w = 0)
    (hx0 : ∀ w, 0 ≤ x w) (hx1 : ∑ w, x w = 1) (e : K.Edge) :
    K.midpointRecoverEdge (K.midpointEvalAffine x) e = x (Sum.inr e) := by
  by_cases het : e.1 ⊆ t.1
  · obtain ⟨i, rfl⟩ := K.exists_faceEdge_eq_of_subset t e het
    let A := x (Sum.inr (K.faceEdge t i))
    let B := x (Sum.inr (K.faceEdge t (i + 1)))
    let C := x (Sum.inr (K.faceEdge t (i + 2)))
    have hsum : A + B + C = 1 := by
      rw [K.sum_eq_sum_of_midpointSupport hx] at hx1
      have he01 : K.faceEdge t i ≠ K.faceEdge t (i + 1) := K.faceEdge_ne_next t i
      have he02 : K.faceEdge t i ≠ K.faceEdge t (i + 2) := K.faceEdge_ne_add_two t i
      have he12 : K.faceEdge t (i + 1) ≠ K.faceEdge t (i + 2) := by
        simpa only [zmod3_add_one_add_one] using K.faceEdge_ne_next t (i + 1)
      simpa [A, B, C, K.midpointCentralFace_eq t i, he01, he02, he12,
        add_assoc] using hx1
    have hA0 : 0 ≤ A := hx0 _
    have hB0 : 0 ≤ B := hx0 _
    have hC0 : 0 ≤ C := hx0 _
    rw [K.midpointRecoverEdge_faceEdge, K.midpointEval_central_coord t i hx]
    have hnext := K.midpointEval_central_coord t (i + 1) hx
    simp only [zmod3_add_one_add_two] at hnext
    rw [hnext]
    change max 0 (min (2 * ((A + C) / 2))
      (min (2 * ((B + A) / 2))
        (2 * ((A + C) / 2 + (B + A) / 2) - 1))) = A
    have hfirst : 2 * ((A + C) / 2) = A + C := by ring
    have hsecond : 2 * ((B + A) / 2) = B + A := by ring
    have hthird : 2 * ((A + C) / 2 + (B + A) / 2) - 1 = A := by linarith
    rw [hfirst, hsecond, hthird]
    have hinner : min (B + A) A = A := min_eq_right (by linarith)
    rw [hinner, min_eq_right (by linarith), max_eq_right hA0]
  · have hnotmem : Sum.inr e ∉ K.midpointCentralFace t := by
      intro he
      rw [midpointCentralFace] at he
      obtain ⟨j, -, heq⟩ := Finset.mem_image.mp he
      apply het
      rw [← Sum.inr.inj heq]
      exact K.faceEdge_subset_face t j
    have hface : K.midpointCentralFace t ∈ K.midpointFacesOver t :=
      Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hend : K.edgeFirst e ∉ t.1 ∨ K.edgeSecond e ∉ t.1 := by
      by_contra h
      simp only [not_or, not_not] at h
      apply het
      rw [K.edge_eq_pair]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact h.1
      · exact h.2
    rw [midpointRecoverEdge]
    rcases hend with hfirst | hsecond
    · rw [K.midpointEvalAffine_support t hface hx hfirst, mul_zero]
      have hle : min 0
          (min (2 * K.midpointEvalAffine x (K.edgeSecond e))
            (2 * (0 + K.midpointEvalAffine x (K.edgeSecond e)) - 1)) ≤ 0 :=
        min_le_left _ _
      rw [max_eq_left hle]
      exact (hx (Sum.inr e) hnotmem).symm
    · rw [K.midpointEvalAffine_support t hface hx hsecond, mul_zero]
      have hle : min 0
          (2 * (K.midpointEvalAffine x (K.edgeFirst e) + 0) - 1) ≤ 0 := min_le_left _ _
      have hle' : min (2 * K.midpointEvalAffine x (K.edgeFirst e))
          (min 0 (2 * (K.midpointEvalAffine x (K.edgeFirst e) + 0) - 1)) ≤ 0 :=
        (min_le_right _ _).trans hle
      rw [max_eq_left hle']
      exact (hx (Sum.inr e) hnotmem).symm
theorem midpointRecover_midpointEvalAffine (x : K.midpointComplex.realization) :
    K.midpointRecover (K.midpointEvalAffine x.1) = x.1 := by
  obtain ⟨s, hs, hxs⟩ := x.2.2
  obtain ⟨t, hst⟩ := K.exists_parentFace_of_mem_midpointFaces hs
  rw [midpointFacesOver, Finset.mem_union] at hst
  funext w
  rcases hst with hcorner | hcentral
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hcorner
    rcases w with v | e
    · exact K.midpointRecoverOld_corner t i hxs x.2.1.1 x.2.1.2 v
    · exact K.midpointRecoverEdge_corner t i hxs x.2.1.1 x.2.1.2 e
  · rw [Finset.mem_singleton.mp hcentral] at hxs
    rcases w with v | e
    · exact K.midpointRecoverOld_central t hxs x.2.1.1 x.2.1.2 v
    · exact K.midpointRecoverEdge_central t hxs x.2.1.1 x.2.1.2 e
theorem injective_midpointEvalAffine_on_realization :
    Function.Injective (fun x : K.midpointComplex.realization => K.midpointEvalAffine x.1) := by
  intro x y hxy
  apply Subtype.ext
  exact (K.midpointRecover_midpointEvalAffine x).symm.trans
    ((congrArg K.midpointRecover hxy).trans (K.midpointRecover_midpointEvalAffine y))
theorem face_eq_image_faceVertex (t : K.Face) :
    t.1 = Finset.univ.image (K.faceVertex t) := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, rfl⟩ := K.exists_faceVertex_eq_of_mem t hv
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · intro hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact K.faceVertex_mem t i
theorem sum_faceVertex_coords (t : K.Face) (p : K.Vertex → ℝ)
    (hsupp : ∀ v ∉ t.1, p v = 0) (hsum : ∑ v, p v = 1) (i : ZMod 3) :
    p (K.faceVertex t i) + p (K.faceVertex t (i + 1)) +
      p (K.faceVertex t (i + 2)) = 1 := by
  have hsum' : ∑ v ∈ t.1, p v = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ t.1) (fun v _ hv => hsupp v hv)
  rw [K.face_eq_image_faceVertex t, Finset.sum_image] at hsum'
  · have hu : (Finset.univ : Finset (ZMod 3)) = {i, i + 1, i + 2} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j
    rw [hu] at hsum'
    have hi01 : i ≠ i + 1 := (by decide : ∀ i : ZMod 3, i ≠ i + 1) i
    have hi02 : i ≠ i + 2 := (by decide : ∀ i : ZMod 3, i ≠ i + 2) i
    have hi12 : i + 1 ≠ i + 2 := (by decide : ∀ i : ZMod 3, i + 1 ≠ i + 2) i
    simpa [hi01, hi02, hi12, add_assoc] using hsum'
  · exact fun a _ b _ hab => K.faceVertex_injective t hab
noncomputable def midpointCornerWeights (t : K.Face) (i : ZMod 3)
    (p : K.Vertex → ℝ) : K.MidpointVertex → ℝ := fun w =>
  if w = Sum.inl (K.faceVertex t i) then 2 * p (K.faceVertex t i) - 1
  else if w = Sum.inr (K.faceEdge t i) then 2 * p (K.faceVertex t (i + 1))
  else if w = Sum.inr (K.faceEdge t (i + 2)) then 2 * p (K.faceVertex t (i + 2))
  else 0
@[simp] theorem midpointCornerWeights_old (t : K.Face) (i : ZMod 3)
    (p : K.Vertex → ℝ) :
    K.midpointCornerWeights t i p (Sum.inl (K.faceVertex t i)) =
      2 * p (K.faceVertex t i) - 1 := by
  simp [midpointCornerWeights]
@[simp] theorem midpointCornerWeights_nextEdge (t : K.Face) (i : ZMod 3)
    (p : K.Vertex → ℝ) :
    K.midpointCornerWeights t i p (Sum.inr (K.faceEdge t i)) =
      2 * p (K.faceVertex t (i + 1)) := by
  simp [midpointCornerWeights]
@[simp] theorem midpointCornerWeights_prevEdge (t : K.Face) (i : ZMod 3)
    (p : K.Vertex → ℝ) :
    K.midpointCornerWeights t i p (Sum.inr (K.faceEdge t (i + 2))) =
      2 * p (K.faceVertex t (i + 2)) := by
  simp [midpointCornerWeights,
    (K.faceEdge_ne_add_two t i).symm]
theorem midpointCornerWeights_support (t : K.Face) (i : ZMod 3)
    (p : K.Vertex → ℝ) :
    ∀ w ∉ K.midpointCornerFace t i, K.midpointCornerWeights t i p w = 0 := by
  intro w hw
  simp only [midpointCornerWeights]
  split_ifs with h₁ h₂ h₃
  · exact (hw (by simp [midpointCornerFace, h₁])).elim
  · exact (hw (by simp [midpointCornerFace, h₂])).elim
  · exact (hw (by simp [midpointCornerFace, h₃])).elim
  · rfl
theorem midpointCornerWeights_nonneg (t : K.Face) (i : ZMod 3)
    (p : K.Vertex → ℝ) (hp0 : ∀ v, 0 ≤ p v)
    (hi : (2 : ℝ)⁻¹ ≤ p (K.faceVertex t i)) :
    ∀ w, 0 ≤ K.midpointCornerWeights t i p w := by
  intro w
  simp only [midpointCornerWeights]
  split_ifs <;> linarith [hp0 (K.faceVertex t (i + 1)),
    hp0 (K.faceVertex t (i + 2))]
theorem sum_midpointCornerWeights (t : K.Face) (i : ZMod 3)
    (p : K.Vertex → ℝ)
    (hsum : p (K.faceVertex t i) + p (K.faceVertex t (i + 1)) +
      p (K.faceVertex t (i + 2)) = 1) :
    ∑ w, K.midpointCornerWeights t i p w = 1 := by
  rw [K.sum_eq_sum_of_midpointSupport (K.midpointCornerWeights_support t i p)]
  simp [midpointCornerFace, K.faceEdge_ne_add_two t i]
  linarith
noncomputable def midpointCentralWeights (t : K.Face) (p : K.Vertex → ℝ) :
    K.MidpointVertex → ℝ := fun w =>
  ∑ i : ZMod 3, if w = Sum.inr (K.faceEdge t i) then
    1 - 2 * p (K.faceVertex t (i + 2)) else 0
@[simp] theorem midpointCentralWeights_edge (t : K.Face) (p : K.Vertex → ℝ)
    (i : ZMod 3) :
    K.midpointCentralWeights t p (Sum.inr (K.faceEdge t i)) =
      1 - 2 * p (K.faceVertex t (i + 2)) := by
  rw [midpointCentralWeights]
  calc
    (∑ j : ZMod 3, if Sum.inr (K.faceEdge t i) = Sum.inr (K.faceEdge t j) then
        1 - 2 * p (K.faceVertex t (j + 2)) else 0) =
        (if Sum.inr (K.faceEdge t i) = Sum.inr (K.faceEdge t i) then
          1 - 2 * p (K.faceVertex t (i + 2)) else 0) := by
      apply Fintype.sum_eq_single i
      intro j hji
      rw [if_neg]
      intro h
      exact hji (K.faceEdge_injective t (Sum.inr.inj h).symm)
    _ = 1 - 2 * p (K.faceVertex t (i + 2)) := by simp
theorem midpointCentralWeights_support (t : K.Face) (p : K.Vertex → ℝ) :
    ∀ w ∉ K.midpointCentralFace t, K.midpointCentralWeights t p w = 0 := by
  intro w hw
  rw [midpointCentralWeights]
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  intro h
  apply hw
  rw [midpointCentralFace]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩
theorem midpointCentralWeights_nonneg (t : K.Face) (p : K.Vertex → ℝ)
    (hle : ∀ i : ZMod 3, p (K.faceVertex t i) ≤ (2 : ℝ)⁻¹) :
    ∀ w, 0 ≤ K.midpointCentralWeights t p w := by
  intro w
  rw [midpointCentralWeights]
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · linarith [hle (i + 2)]
  · rfl
theorem sum_midpointCentralWeights (t : K.Face) (p : K.Vertex → ℝ)
    (hsum : p (K.faceVertex t 0) + p (K.faceVertex t 1) +
      p (K.faceVertex t 2) = 1) :
    ∑ w, K.midpointCentralWeights t p w = 1 := by
  rw [K.sum_eq_sum_of_midpointSupport (K.midpointCentralWeights_support t p),
    K.midpointCentralFace_eq t 0]
  have he01 : K.faceEdge t 0 ≠ K.faceEdge t 1 := K.faceEdge_ne_next t 0
  have he02 : K.faceEdge t 0 ≠ K.faceEdge t 2 := K.faceEdge_ne_add_two t 0
  have he12 : K.faceEdge t 1 ≠ K.faceEdge t 2 := by
    have h12 : (1 : ZMod 3) + 1 = 2 := by decide
    simpa only [h12] using K.faceEdge_ne_next t 1
  rw [Finset.sum_insert (by simp [he01, he02]),
    Finset.sum_insert (by simp [he12]), Finset.sum_singleton,
    K.midpointCentralWeights_edge, K.midpointCentralWeights_edge,
    K.midpointCentralWeights_edge]
  simp only [zero_add]
  have h12 : (1 : ZMod 3) + 2 = 0 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  rw [h12, h22]
  linarith
theorem exists_midpoint_preimage_in_face (T : K.Face) (p : K.realization)
    (hpt : p ∈ K.faceCarrier T.1) :
    ∃ (x : K.midpointComplex.realization) (s : Finset K.MidpointVertex),
      s ∈ K.midpointFacesOver T ∧ x ∈ K.midpointComplex.faceCarrier s ∧
        K.midpointEvalAffine x.1 = p.1 := by
  have hsum (i : ZMod 3) : p.1 (K.faceVertex T i) +
      p.1 (K.faceVertex T (i + 1)) + p.1 (K.faceVertex T (i + 2)) = 1 :=
    K.sum_faceVertex_coords T p.1 hpt p.2.1.2 i
  by_cases hhigh : ∃ i : ZMod 3, (2 : ℝ)⁻¹ ≤ p.1 (K.faceVertex T i)
  · obtain ⟨i, hi⟩ := hhigh
    let y := K.midpointCornerWeights T i p.1
    have hy0 : ∀ w, 0 ≤ y w := K.midpointCornerWeights_nonneg T i p.1 p.2.1.1 hi
    have hy1 : ∑ w, y w = 1 := K.sum_midpointCornerWeights T i p.1 (hsum i)
    have hySupp : ∀ w ∉ K.midpointCornerFace T i, y w = 0 :=
      K.midpointCornerWeights_support T i p.1
    have hfaceOver : K.midpointCornerFace T i ∈ K.midpointFacesOver T := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hface : K.midpointCornerFace T i ∈ K.midpointComplex.faces := by
      change K.midpointCornerFace T i ∈ K.midpointFaces
      rw [midpointFaces]
      exact Finset.mem_biUnion.mpr ⟨T, by simp, hfaceOver⟩
    let z : K.midpointComplex.realization :=
      ⟨y, ⟨hy0, hy1⟩, K.midpointCornerFace T i, hface, hySupp⟩
    refine ⟨z, K.midpointCornerFace T i, hfaceOver, hySupp, ?_⟩
    change K.midpointEvalAffine y = p.1
    funext v
    by_cases hv : v ∈ T.1
    · obtain ⟨j, rfl⟩ := K.exists_faceVertex_eq_of_mem T hv
      rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with
        h | h | h
      · subst j
        rw [K.midpointEval_corner_self T i hySupp]
        simp only [y, K.midpointCornerWeights_old, K.midpointCornerWeights_nextEdge,
          K.midpointCornerWeights_prevEdge]
        linarith [hsum i]
      · subst j
        rw [K.midpointEval_corner_next T i hySupp]
        simp [y]
      · subst j
        rw [K.midpointEval_corner_prev T i hySupp]
        simp [y]
    · rw [K.midpointEvalAffine_support T hfaceOver hySupp hv, hpt v hv]
  · have hle : ∀ i : ZMod 3, p.1 (K.faceVertex T i) ≤ (2 : ℝ)⁻¹ := by
      intro i
      exact le_of_not_ge (fun hi => hhigh ⟨i, hi⟩)
    let y := K.midpointCentralWeights T p.1
    have hy0 : ∀ w, 0 ≤ y w := K.midpointCentralWeights_nonneg T p.1 hle
    have hy1 : ∑ w, y w = 1 := K.sum_midpointCentralWeights T p.1 (hsum 0)
    have hySupp : ∀ w ∉ K.midpointCentralFace T, y w = 0 :=
      K.midpointCentralWeights_support T p.1
    have hfaceOver : K.midpointCentralFace T ∈ K.midpointFacesOver T :=
      Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hface : K.midpointCentralFace T ∈ K.midpointComplex.faces := by
      change K.midpointCentralFace T ∈ K.midpointFaces
      rw [midpointFaces]
      exact Finset.mem_biUnion.mpr ⟨T, by simp, hfaceOver⟩
    let z : K.midpointComplex.realization :=
      ⟨y, ⟨hy0, hy1⟩, K.midpointCentralFace T, hface, hySupp⟩
    refine ⟨z, K.midpointCentralFace T, hfaceOver, hySupp, ?_⟩
    change K.midpointEvalAffine y = p.1
    funext v
    by_cases hv : v ∈ T.1
    · obtain ⟨i, rfl⟩ := K.exists_faceVertex_eq_of_mem T hv
      rw [K.midpointEval_central_coord T i hySupp]
      simp only [y, K.midpointCentralWeights_edge]
      have hcycle : i + 2 + 2 = i + 1 := zmod3_add_two_add_two i
      rw [hcycle]
      linarith [hsum i]
    · rw [K.midpointEvalAffine_support T hfaceOver hySupp hv, hpt v hv]
theorem surjective_midpointEvalAffine_on_realization :
    ∀ p : K.realization, ∃ x : K.midpointComplex.realization,
      K.midpointEvalAffine x.1 = p.1 := by
  intro p
  obtain ⟨t, ht, hpt⟩ := p.2.2
  obtain ⟨x, s, -, -, hx⟩ :=
    K.exists_midpoint_preimage_in_face ⟨t, ht⟩ p hpt
  exact ⟨x, hx⟩
theorem midpointEvalAffine_nonneg (x : K.midpointComplex.realization) (v : K.Vertex) :
    0 ≤ K.midpointEvalAffine x.1 v := by
  classical
  rw [K.midpointEvalAffine_apply, Finset.sum_apply]
  exact Finset.sum_nonneg fun w _ =>
    mul_nonneg (x.2.1.1 w) (K.midpointPosition_nonneg w v)
theorem sum_midpointEvalAffine (x : K.midpointComplex.realization) :
    ∑ v, K.midpointEvalAffine x.1 v = 1 := by
  classical
  rw [K.midpointEvalAffine_apply]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ v, ∑ w, x.1 w * K.midpointPosition w v =
        ∑ w, ∑ v, x.1 w * K.midpointPosition w v := Finset.sum_comm
    _ = ∑ w, x.1 w * ∑ v, K.midpointPosition w v := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum]
    _ = ∑ w, x.1 w := by simp [K.sum_midpointPosition]
    _ = 1 := x.2.1.2
noncomputable def midpointEval (x : K.midpointComplex.realization) : K.realization := by
  refine ⟨K.midpointEvalAffine x.1,
    ⟨K.midpointEvalAffine_nonneg x, K.sum_midpointEvalAffine x⟩, ?_⟩
  obtain ⟨s, hs, hxs⟩ := x.2.2
  obtain ⟨t, hst⟩ := K.exists_parentFace_of_mem_midpointFaces hs
  exact ⟨t.1, t.2, fun v hv => K.midpointEvalAffine_support t hst hxs hv⟩
@[simp] theorem midpointEval_val (x : K.midpointComplex.realization) :
    (K.midpointEval x).1 = K.midpointEvalAffine x.1 := rfl
theorem continuous_midpointEval : Continuous K.midpointEval := by
  apply Continuous.subtype_mk
  exact K.midpointEvalAffine.continuous_of_finiteDimensional.comp continuous_subtype_val
theorem midpointEval_mem_parentFace
    (t : K.Face) {s : Finset K.MidpointVertex} (hs : s ∈ K.midpointFacesOver t)
    (x : K.midpointComplex.realization) (hx : x ∈ K.midpointComplex.faceCarrier s) :
    K.midpointEval x ∈ K.faceCarrier t.1 := by
  intro v hv
  exact K.midpointEvalAffine_support t hs hx hv
theorem midpointEval_affineOnFace
    {s : Finset K.MidpointVertex} (_ : s ∈ K.midpointFaces) :
    ∃ a : (K.MidpointVertex → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ),
      ∀ x : K.midpointComplex.realization,
        x ∈ K.midpointComplex.faceCarrier s → (K.midpointEval x).1 = a x.1 :=
  ⟨K.midpointEvalAffine, fun _ _ => rfl⟩
theorem injective_midpointEval : Function.Injective K.midpointEval := by
  intro x y hxy
  apply K.injective_midpointEvalAffine_on_realization
  exact congrArg Subtype.val hxy
theorem surjective_midpointEval : Function.Surjective K.midpointEval := by
  intro p
  obtain ⟨x, hx⟩ := K.surjective_midpointEvalAffine_on_realization p
  exact ⟨x, Subtype.ext hx⟩
noncomputable def midpointHomeomorph :
    K.midpointComplex.realization ≃ₜ K.realization :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective K.midpointEval
      ⟨K.injective_midpointEval, K.surjective_midpointEval⟩)
    K.continuous_midpointEval
@[simp] theorem midpointHomeomorph_apply (x : K.midpointComplex.realization) :
    K.midpointHomeomorph x = K.midpointEval x := rfl
noncomputable abbrev midpointSubdivision : K.Subdivision where
  refined := K.midpointComplex
  homeo := K.midpointHomeomorph
  affineOnFace := by
    intro s hs
    exact K.midpointEval_affineOnFace hs
  subordinate := by
    intro s hs
    obtain ⟨t, hst⟩ := K.exists_parentFace_of_mem_midpointFaces hs
    exact ⟨t.1, t.2, fun x hx => K.midpointEval_mem_parentFace t hst x hx⟩
@[simp] theorem midpointSubdivision_refined :
    K.midpointSubdivision.refined = K.midpointComplex := rfl
theorem midpointSubdivision_homeo_apply (x : K.midpointComplex.realization) :
    K.midpointSubdivision.homeo x = K.midpointEval x := rfl
end IntrinsicTwoComplex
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
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
noncomputable def facePoint (t : K.Face) (v : t.1) : K.realization :=
  K.vertexPoint ⟨v.1, t.1, t.2, v.2⟩
@[simp] theorem facePoint_val (t : K.Face) (v : t.1) :
    (K.facePoint t v).1 = Pi.single v.1 1 := rfl
theorem facePoint_mem_faceCarrier (t : K.Face) (v : t.1) :
    K.facePoint t v ∈ K.faceCarrier t.1 :=
  (K.vertexPoint_mem_faceCarrier_iff ⟨v.1, t.1, t.2, v.2⟩ t.1).mpr v.2
theorem sum_face_coords (t : K.Face) (x : K.realization)
    (hx : x ∈ K.faceCarrier t.1) :
    ∑ v : t.1, x.1 v.1 = 1 := by
  rw [Finset.sum_coe_sort]
  calc
    ∑ v ∈ t.1, x.1 v = ∑ v, x.1 v :=
      Finset.sum_subset (Finset.subset_univ t.1) (fun v _ hv => hx v hv)
    _ = 1 := x.2.1.2
theorem face_affineCombination_eq (t : K.Face) (x : K.realization)
    (hx : x ∈ K.faceCarrier t.1) :
    (Finset.univ.affineCombination ℝ
      (fun v : t.1 => (K.facePoint t v).1) (fun v => x.1 v.1)) = x.1 := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (K.sum_face_coords t x hx)]
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, K.facePoint_val]
  by_cases hw : w ∈ t.1
  · let v : t.1 := ⟨w, hw⟩
    rw [Finset.sum_eq_single v]
    · simp [v]
    · intro u _ huv
      have huw : u.1 ≠ w := fun h => huv (Subtype.ext h)
      simp [huw]
    · simp
  · have hxw : x.1 w = 0 := hx w hw
    rw [hxw]
    apply Finset.sum_eq_zero
    intro v _
    have hvw : v.1 ≠ w := fun h => hw (h ▸ v.2)
    simp [hvw]
theorem affine_mem_convexHull_facePoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : K.Face) (a : (K.Vertex → ℝ) →ᵃ[ℝ] E)
    (x : K.realization) (hx : x ∈ K.faceCarrier t.1) :
    a x.1 ∈ convexHull ℝ
      (Set.range fun v : t.1 => a (K.facePoint t v).1) := by
  let w : t.1 → ℝ := fun v => x.1 v.1
  have hw0 : ∀ v ∈ (Finset.univ : Finset t.1), 0 ≤ w v :=
    fun v _ => x.2.1.1 v.1
  have hw1 : ∑ v ∈ (Finset.univ : Finset t.1), w v = 1 := by
    simpa only [Finset.sum_const_zero, w] using K.sum_face_coords t x hx
  have hmem := affineCombination_mem_convexHull hw0 hw1
    (v := fun v : t.1 => a (K.facePoint t v).1)
  have heq : a x.1 = (Finset.univ.affineCombination ℝ
      (fun v : t.1 => a (K.facePoint t v).1) w) := by
    calc
      a x.1 = a (Finset.univ.affineCombination ℝ
          (fun v : t.1 => (K.facePoint t v).1) w) := by
        rw [K.face_affineCombination_eq t x hx]
      _ = Finset.univ.affineCombination ℝ
          (a ∘ fun v : t.1 => (K.facePoint t v).1) w :=
        Finset.map_affineCombination _ _ _ hw1 a
      _ = Finset.univ.affineCombination ℝ
          (fun v : t.1 => a (K.facePoint t v).1) w := rfl
  rwa [← heq] at hmem
theorem exists_facePoints_dist_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : K.Face) (a : (K.Vertex → ℝ) →ᵃ[ℝ] E)
    (x y : K.realization) (hx : x ∈ K.faceCarrier t.1)
    (hy : y ∈ K.faceCarrier t.1) :
    ∃ v w : t.1,
      dist (a x.1) (a y.1) ≤
        dist (a (K.facePoint t v).1) (a (K.facePoint t w).1) := by
  obtain ⟨p, ⟨v, rfl⟩, q, ⟨w, rfl⟩, hpq⟩ :=
    convexHull_exists_dist_ge2
      (K.affine_mem_convexHull_facePoints t a x hx)
      (K.affine_mem_convexHull_facePoints t a y hy)
  exact ⟨v, w, hpq⟩
theorem affine_map_midpoint
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E →ᵃ[ℝ] F) (x y : E) :
    a (midpoint ℝ x y) = midpoint ℝ (a x) (a y) := by
  let s : Finset Bool := {false, true}
  let p : Bool → E := fun b => if b then y else x
  let w : Bool → ℝ := fun _ => (2 : ℝ)⁻¹
  have hw : ∑ i ∈ s, w i = 1 := by simp [s, w]
  have hs : s.affineCombination ℝ p w = midpoint ℝ x y := by
    simp only [s, p, w, Finset.affineCombination_eq_linear_combination, hw,
      Finset.sum_insert, Finset.mem_singleton, Bool.false_eq_true, not_false_eq_true,
      Finset.sum_singleton, if_false, if_true, midpoint, AffineMap.lineMap_apply_module]
    congr 1
    norm_num
  have ht : s.affineCombination ℝ (a ∘ p) w = midpoint ℝ (a x) (a y) := by
    simp only [s, p, w, Finset.affineCombination_eq_linear_combination, hw,
      Finset.sum_insert, Finset.mem_singleton, Bool.false_eq_true, not_false_eq_true,
      Finset.sum_singleton, Function.comp_apply, if_false, if_true, midpoint,
      AffineMap.lineMap_apply_module]
    congr 1
    norm_num
  rw [← hs, Finset.map_affineCombination s p w hw a, ht]
theorem midpointPosition_faceEdge (t : K.Face) (i : ZMod 3) :
    K.midpointPosition (Sum.inr (K.faceEdge t i)) =
      midpoint ℝ (Pi.single (K.faceVertex t i) 1 : K.Vertex → ℝ)
        (Pi.single (K.faceVertex t (i + 1)) 1 : K.Vertex → ℝ) := by
  funext v
  by_cases hvi : v = K.faceVertex t i
  · subst v
    simp [midpoint, AffineMap.lineMap_apply_module, K.faceVertex_ne_next t i]
    norm_num
  · by_cases hvj : v = K.faceVertex t (i + 1)
    · subst v
      simp [midpoint, AffineMap.lineMap_apply_module, hvi]
    · have hvEdge : v ∉ (K.faceEdge t i).1 := by
        simp [hvi, hvj]
      simp [midpointPosition, midpoint, AffineMap.lineMap_apply_module, hvi, hvj]
theorem midpointEval_facePoint
    (s : K.midpointComplex.Face) (w : s.1) :
    (K.midpointEval (K.midpointComplex.facePoint s w)).1 =
      K.midpointPosition w.1 := by
  rw [K.midpointEval_val, K.midpointEvalAffine_apply]
  simp only [K.midpointComplex.facePoint_val]
  let q : K.MidpointVertex := w.1
  change (∑ u : K.MidpointVertex,
    (Pi.single q 1 : K.MidpointVertex → ℝ) u • K.midpointPosition u) =
      K.midpointPosition q
  rw [Finset.sum_eq_single q]
  · simp []
  · intro u _ huw
    simp [huw]
  · simp
theorem midpointEvalAffine_facePoint
    (s : K.midpointComplex.Face) (w : s.1) :
    K.midpointEvalAffine (K.midpointComplex.facePoint s w).1 =
      K.midpointPosition w.1 := by
  simpa only [← K.midpointEval_val] using K.midpointEval_facePoint s w
def Subdivision.MeshLE {K : IntrinsicTwoComplex} (R : K.Subdivision) (d : ℝ) : Prop :=
  ∀ t ∈ R.refined.faces, ∀ x ∈ R.refined.faceCarrier t,
    ∀ y ∈ R.refined.faceCarrier t, dist (R.homeo x) (R.homeo y) ≤ d
theorem Subdivision.meshLE_nonneg {K : IntrinsicTwoComplex} {R : K.Subdivision} {d : ℝ}
    (hR : R.MeshLE d) (t : R.refined.Face) : 0 ≤ d := by
  have htpos : 0 < t.1.card := by rw [R.refined.faces_card t.1 t.2]; decide
  obtain ⟨v, hv⟩ := Finset.card_pos.mp htpos
  let p := R.refined.facePoint t ⟨v, hv⟩
  simpa only [dist_self] using hR t.1 t.2 p
    (R.refined.facePoint_mem_faceCarrier t _) p
    (R.refined.facePoint_mem_faceCarrier t _)
theorem dist_midpointPosition_corner_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : K.Face) (i : ZMod 3) (a : (K.Vertex → ℝ) →ᵃ[ℝ] E)
    {d : ℝ} (hd : 0 ≤ d)
    (hvertex : ∀ j k : ZMod 3,
      dist (a (Pi.single (K.faceVertex t j) 1))
        (a (Pi.single (K.faceVertex t k) 1)) ≤ d)
    {w z : K.MidpointVertex} (hw : w ∈ K.midpointCornerFace t i)
    (hz : z ∈ K.midpointCornerFace t i) :
    dist (a (K.midpointPosition w)) (a (K.midpointPosition z)) ≤ d / 2 := by
  let P : ZMod 3 → E := fun j => a (Pi.single (K.faceVertex t j) 1)
  have hedge (j : ZMod 3) :
      a (K.midpointPosition (Sum.inr (K.faceEdge t j))) =
        midpoint ℝ (P j) (P (j + 1)) := by
    rw [K.midpointPosition_faceEdge t j, affine_map_midpoint]
  have hold (j : ZMod 3) :
      a (K.midpointPosition (Sum.inl (K.faceVertex t j))) = P j := rfl
  have hw' : w = Sum.inl (K.faceVertex t i) ∨
      w = Sum.inr (K.faceEdge t i) ∨
      w = Sum.inr (K.faceEdge t (i + 2)) := by
    simpa [midpointCornerFace] using hw
  have hz' : z = Sum.inl (K.faceVertex t i) ∨
      z = Sum.inr (K.faceEdge t i) ∨
      z = Sum.inr (K.faceEdge t (i + 2)) := by
    simpa [midpointCornerFace] using hz
  rcases hw' with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl
  · rw [hold, dist_self]
    positivity
  · rw [hold, hedge, dist_left_midpoint]
    norm_num
    calc
      (1 / 2 : ℝ) * dist (P i) (P (i + 1)) ≤ (1 / 2) * d :=
        mul_le_mul_of_nonneg_left (hvertex i (i + 1)) (by norm_num)
      _ = d / 2 := by ring
  · rw [hold, hedge]
    have hcycle : i + 2 + 1 = i := zmod3_add_two_add_one i
    rw [hcycle, dist_right_midpoint]
    norm_num
    calc
      (1 / 2 : ℝ) * dist (P (i + 2)) (P i) ≤ (1 / 2) * d :=
        mul_le_mul_of_nonneg_left (hvertex (i + 2) i) (by norm_num)
      _ = d / 2 := by ring
  · rw [hedge, hold, dist_midpoint_left]
    norm_num
    calc
      (1 / 2 : ℝ) * dist (P i) (P (i + 1)) ≤ (1 / 2) * d :=
        mul_le_mul_of_nonneg_left (hvertex i (i + 1)) (by norm_num)
      _ = d / 2 := by ring
  · rw [hedge, dist_self]
    positivity
  · rw [hedge, hedge]
    have hcycle : i + 2 + 1 = i := zmod3_add_two_add_one i
    rw [hcycle, midpoint_comm (R := ℝ) (P (i + 2)) (P i)]
    calc
      dist (midpoint ℝ (P i) (P (i + 1)))
          (midpoint ℝ (P i) (P (i + 2))) ≤
          (dist (P i) (P i) + dist (P (i + 1)) (P (i + 2))) / 2 :=
        dist_midpoint_midpoint_le _ _ _ _
      _ ≤ d / 2 := by simp only [dist_self, zero_add]; gcongr; exact hvertex _ _
  · rw [hedge, hold]
    have hcycle : i + 2 + 1 = i := zmod3_add_two_add_one i
    rw [hcycle, dist_midpoint_right]
    norm_num
    calc
      (1 / 2 : ℝ) * dist (P (i + 2)) (P i) ≤ (1 / 2) * d :=
        mul_le_mul_of_nonneg_left (hvertex (i + 2) i) (by norm_num)
      _ = d / 2 := by ring
  · rw [hedge, hedge]
    have hcycle : i + 2 + 1 = i := zmod3_add_two_add_one i
    rw [hcycle, midpoint_comm (R := ℝ) (P (i + 2)) (P i), dist_comm]
    calc
      dist (midpoint ℝ (P i) (P (i + 1)))
          (midpoint ℝ (P i) (P (i + 2))) ≤
          (dist (P i) (P i) + dist (P (i + 1)) (P (i + 2))) / 2 :=
        dist_midpoint_midpoint_le _ _ _ _
      _ ≤ d / 2 := by simp only [dist_self, zero_add]; gcongr; exact hvertex _ _
  · rw [hedge, dist_self]
    positivity
theorem dist_midpointPosition_central_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : K.Face) (a : (K.Vertex → ℝ) →ᵃ[ℝ] E)
    {d : ℝ} (hd : 0 ≤ d)
    (hvertex : ∀ j k : ZMod 3,
      dist (a (Pi.single (K.faceVertex t j) 1))
        (a (Pi.single (K.faceVertex t k) 1)) ≤ d)
    {w z : K.MidpointVertex} (hw : w ∈ K.midpointCentralFace t)
    (hz : z ∈ K.midpointCentralFace t) :
    dist (a (K.midpointPosition w)) (a (K.midpointPosition z)) ≤ d / 2 := by
  let P : ZMod 3 → E := fun j => a (Pi.single (K.faceVertex t j) 1)
  have hedge (j : ZMod 3) :
      a (K.midpointPosition (Sum.inr (K.faceEdge t j))) =
        midpoint ℝ (P j) (P (j + 1)) := by
    rw [K.midpointPosition_faceEdge t j, affine_map_midpoint]
  rw [midpointCentralFace] at hw hz
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
  rcases (by decide : ∀ j k : ZMod 3, k = j ∨ k = j + 1 ∨ k = j + 2) j k with
    rfl | rfl | rfl
  · rw [hedge, dist_self]
    positivity
  · rw [hedge, hedge, midpoint_comm (R := ℝ) (P j) (P (j + 1))]
    calc
      dist (midpoint ℝ (P (j + 1)) (P j))
          (midpoint ℝ (P (j + 1)) (P (j + 1 + 1))) ≤
          (dist (P (j + 1)) (P (j + 1)) +
            dist (P j) (P (j + 1 + 1))) / 2 :=
        dist_midpoint_midpoint_le _ _ _ _
      _ ≤ d / 2 := by simp only [dist_self, zero_add]; gcongr; exact hvertex _ _
  · rw [hedge, hedge]
    have hcycle : j + 2 + 1 = j := zmod3_add_two_add_one j
    rw [hcycle, midpoint_comm (R := ℝ) (P (j + 2)) (P j)]
    calc
      dist (midpoint ℝ (P j) (P (j + 1)))
          (midpoint ℝ (P j) (P (j + 2))) ≤
          (dist (P j) (P j) + dist (P (j + 1)) (P (j + 2))) / 2 :=
        dist_midpoint_midpoint_le _ _ _ _
      _ ≤ d / 2 := by simp only [dist_self, zero_add]; gcongr; exact hvertex _ _
theorem Subdivision.meshLE_trans_midpoint
    {K : IntrinsicTwoComplex} (R : K.Subdivision) {d : ℝ}
    (hR : R.MeshLE d) :
    (R.trans R.refined.midpointSubdivision).MeshLE (d / 2) := by
  intro s hs x hx y hy
  change dist (R.homeo (R.refined.midpointHomeomorph x))
    (R.homeo (R.refined.midpointHomeomorph y)) ≤ d / 2
  rw [R.refined.midpointHomeomorph_apply, R.refined.midpointHomeomorph_apply]
  obtain ⟨t, hst⟩ := R.refined.exists_parentFace_of_mem_midpointFaces hs
  obtain ⟨a, ha⟩ := R.affineOnFace t.1 t.2
  have hxParent : R.refined.midpointEval x ∈ R.refined.faceCarrier t.1 :=
    R.refined.midpointEval_mem_parentFace t hst x hx
  have hyParent : R.refined.midpointEval y ∈ R.refined.faceCarrier t.1 :=
    R.refined.midpointEval_mem_parentFace t hst y hy
  have hvertex : ∀ j k : ZMod 3,
      dist (a (Pi.single (R.refined.faceVertex t j) 1))
        (a (Pi.single (R.refined.faceVertex t k) 1)) ≤ d := by
    intro j k
    let v : t.1 := ⟨R.refined.faceVertex t j, R.refined.faceVertex_mem t j⟩
    let w : t.1 := ⟨R.refined.faceVertex t k, R.refined.faceVertex_mem t k⟩
    have h := hR t.1 t.2 (R.refined.facePoint t v)
      (R.refined.facePoint_mem_faceCarrier t v) (R.refined.facePoint t w)
      (R.refined.facePoint_mem_faceCarrier t w)
    change dist ((R.homeo (R.refined.facePoint t v)).1)
      ((R.homeo (R.refined.facePoint t w)).1) ≤ d at h
    rw [ha _ (R.refined.facePoint_mem_faceCarrier t v),
      ha _ (R.refined.facePoint_mem_faceCarrier t w)] at h
    simpa only [R.refined.facePoint_val, v, w] using h
  let b : (R.refined.midpointComplex.Vertex → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ) :=
    a.comp R.refined.midpointEvalAffine
  let S : R.refined.midpointComplex.Face := ⟨s, hs⟩
  obtain ⟨v, w, hvw⟩ :=
    R.refined.midpointComplex.exists_facePoints_dist_ge S b x y hx hy
  have hxy : dist (R.homeo (R.refined.midpointEval x))
      (R.homeo (R.refined.midpointEval y)) = dist (b x.1) (b y.1) := by
    change dist ((R.homeo (R.refined.midpointEval x)).1)
      ((R.homeo (R.refined.midpointEval y)).1) = _
    rw [ha _ hxParent, ha _ hyParent]
    rfl
  rw [hxy]
  refine hvw.trans ?_
  have hbv : b (R.refined.midpointComplex.facePoint S v).1 =
      a (R.refined.midpointPosition v.1) := by
    change a (R.refined.midpointEvalAffine
      (R.refined.midpointComplex.facePoint S v).1) = _
    rw [R.refined.midpointEvalAffine_facePoint S v]
  have hbw : b (R.refined.midpointComplex.facePoint S w).1 =
      a (R.refined.midpointPosition w.1) := by
    change a (R.refined.midpointEvalAffine
      (R.refined.midpointComplex.facePoint S w).1) = _
    rw [R.refined.midpointEvalAffine_facePoint S w]
  rw [hbv, hbw]
  have hd : 0 ≤ d := R.meshLE_nonneg hR t
  rw [midpointFacesOver, Finset.mem_union] at hst
  rcases hst with hcorner | hcentral
  · obtain ⟨i, -, hsi⟩ := Finset.mem_image.mp hcorner
    have hv : v.1 ∈ R.refined.midpointCornerFace t i := by rw [hsi]; exact v.2
    have hw : w.1 ∈ R.refined.midpointCornerFace t i := by rw [hsi]; exact w.2
    exact R.refined.dist_midpointPosition_corner_le t i a hd hvertex hv hw
  · have hscentral : s = R.refined.midpointCentralFace t :=
      Finset.mem_singleton.mp hcentral
    have hv : v.1 ∈ R.refined.midpointCentralFace t := by rw [← hscentral]; exact v.2
    have hw : w.1 ∈ R.refined.midpointCentralFace t := by rw [← hscentral]; exact w.2
    exact R.refined.dist_midpointPosition_central_le t a hd hvertex hv hw
theorem Subdivision.refl_meshLE (K : IntrinsicTwoComplex) :
    (Subdivision.refl K).MeshLE 1 := by
  intro t ht x hx y hy
  change dist x.1 y.1 ≤ 1
  rw [dist_pi_le_iff zero_le_one]
  intro v
  rw [Real.dist_eq, abs_le]
  have hxv := mem_Icc_of_mem_stdSimplex x.2.1 v
  have hyv := mem_Icc_of_mem_stdSimplex y.2.1 v
  rcases hxv with ⟨hx0, hx1⟩
  rcases hyv with ⟨hy0, hy1⟩
  constructor <;> linarith
noncomputable def iteratedMidpointSubdivision (K : IntrinsicTwoComplex) :
    (n : ℕ) → K.Subdivision
  | 0 => Subdivision.refl K
  | n + 1 =>
      let R := K.iteratedMidpointSubdivision n
      R.trans R.refined.midpointSubdivision
@[simp] theorem iteratedMidpointSubdivision_zero (K : IntrinsicTwoComplex) :
    K.iteratedMidpointSubdivision 0 = Subdivision.refl K := rfl
theorem iteratedMidpointSubdivision_succ (K : IntrinsicTwoComplex) (n : ℕ) :
    K.iteratedMidpointSubdivision (n + 1) =
      (K.iteratedMidpointSubdivision n).trans
        (K.iteratedMidpointSubdivision n).refined.midpointSubdivision := rfl
theorem hasSurfaceEdgeValence_iteratedMidpointSubdivision
    (K : IntrinsicTwoComplex) (hK : K.HasSurfaceEdgeValence) :
    ∀ n, (K.iteratedMidpointSubdivision n).refined.HasSurfaceEdgeValence := by
  intro n
  induction n with
  | zero =>
      simpa [iteratedMidpointSubdivision] using hK
  | succ n ih =>
      exact
        (K.iteratedMidpointSubdivision n).refined.hasSurfaceEdgeValence_midpointComplex ih
theorem iteratedMidpointSubdivision_meshLE (K : IntrinsicTwoComplex) (n : ℕ) :
    (K.iteratedMidpointSubdivision n).MeshLE ((1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simpa using Subdivision.refl_meshLE K
  | succ n ih =>
      rw [K.iteratedMidpointSubdivision_succ n]
      have h := (K.iteratedMidpointSubdivision n).meshLE_trans_midpoint ih
      convert h using 1
      rw [pow_succ]
      ring
theorem exists_subdivision_mesh_lt (K : IntrinsicTwoComplex) {eps : ℝ} (heps : 0 < eps) :
    ∃ R : K.Subdivision, ∀ t ∈ R.refined.faces,
      ∀ x ∈ R.refined.faceCarrier t, ∀ y ∈ R.refined.faceCarrier t,
        dist (R.homeo x) (R.homeo y) < eps := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one heps (by norm_num : (1 / 2 : ℝ) < 1)
  let R := K.iteratedMidpointSubdivision n
  refine ⟨R, ?_⟩
  intro t ht x hx y hy
  exact (K.iteratedMidpointSubdivision_meshLE n t ht x hx y hy).trans_lt hn
theorem exists_subdivision_image_dist_lt (K : IntrinsicTwoComplex)
    {h : K.realization → Plane} (hcont : Continuous h)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ R : K.Subdivision, ∀ t ∈ R.refined.faces,
      ∀ x ∈ R.refined.faceCarrier t, ∀ y ∈ R.refined.faceCarrier t,
        dist (h (R.homeo x)) (h (R.homeo y)) < eps := by
  have huniform : UniformContinuousOn h (Set.univ : Set K.realization) :=
    isCompact_univ.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨delta, hdelta, hcontrol⟩ :=
    (Metric.uniformContinuousOn_iff.mp huniform) eps heps
  obtain ⟨R, hR⟩ := K.exists_subdivision_mesh_lt hdelta
  refine ⟨R, ?_⟩
  intro t ht x hx y hy
  exact hcontrol (R.homeo x) (Set.mem_univ _) (R.homeo y) (Set.mem_univ _)
    (hR t ht x hx y hy)
theorem exists_subdivision_subordinate_openCover (K : IntrinsicTwoComplex)
    {I : Type*} (U : I → Set K.realization) (hU : ∀ i, IsOpen (U i))
    (hcover : (Set.univ : Set K.realization) ⊆ ⋃ i, U i) :
    ∃ R : K.Subdivision, ∀ t ∈ R.refined.faces,
      ∃ i, ∀ x ∈ R.refined.faceCarrier t, R.homeo x ∈ U i := by
  obtain ⟨delta, hdelta, hLebesgue⟩ :=
    lebesgue_number_lemma_of_metric (s := (Set.univ : Set K.realization))
      isCompact_univ hU hcover
  obtain ⟨R, hR⟩ := K.exists_subdivision_mesh_lt hdelta
  refine ⟨R, ?_⟩
  intro t ht
  have htpos : 0 < t.card := by rw [R.refined.faces_card t ht]; decide
  obtain ⟨v, hv⟩ := Finset.card_pos.mp htpos
  let T : R.refined.Face := ⟨t, ht⟩
  let p := R.refined.facePoint T ⟨v, hv⟩
  obtain ⟨i, hi⟩ := hLebesgue (R.homeo p) (Set.mem_univ _)
  refine ⟨i, fun x hx => hi ?_⟩
  rw [Metric.mem_ball]
  rw [dist_comm]
  exact hR t ht p (R.refined.facePoint_mem_faceCarrier T _) x hx
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

namespace LeanEval.Topology.ClassificationOfSurfaces.Moise
structure PartialTriangulation (S : Type*) [TopologicalSpace S] where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  [vertexDecidableEq : DecidableEq Vertex]
  faces : Finset (Finset Vertex)
  faces_card : ∀ t ∈ faces, t.card = 3
  embed : GeometricRealization Vertex faces → S
  isEmbedding : _root_.Topology.IsEmbedding embed
instance {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S) : Fintype T.Vertex := T.vertexFintype
instance {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S) : DecidableEq T.Vertex := T.vertexDecidableEq
namespace PartialTriangulation
variable {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S)
abbrev toIntrinsic : IntrinsicTwoComplex where
  Vertex := T.Vertex
  faces := T.faces
  faces_card := T.faces_card
noncomputable abbrev refine (R : T.toIntrinsic.Subdivision) : PartialTriangulation S where
  Vertex := R.refined.Vertex
  faces := R.refined.faces
  faces_card := R.refined.faces_card
  embed := T.embed ∘ R.homeo
  isEmbedding := T.isEmbedding.comp R.homeo.isEmbedding
def BoundaryFacewiseRegular [ChartedSpace (EuclideanHalfSpace 2) S] : Prop :=
  ∀ t ∈ T.faces, ∃ b : Finset T.Vertex,
    b ⊆ t ∧ b.card ≤ 2 ∧
      ∀ x : T.toIntrinsic.realization, x ∈ T.toIntrinsic.faceCarrier t →
        (T.embed x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S ↔
          x ∈ T.toIntrinsic.faceCarrier b)
theorem IntrinsicTwoComplex.Subdivision.affineIndependent_vertexImages
    {K : IntrinsicTwoComplex} (R : K.Subdivision)
    (t : R.refined.Face) :
    AffineIndependent ℝ
      (fun v : t.1 ↦ (R.homeo (R.refined.facePoint t v)).1) := by
  classical
  obtain ⟨a, ha⟩ := R.affineOnFace t.1 t.2
  let f : Plane →ᵃ[ℝ] (K.Vertex → ℝ) :=
    a.comp (R.refined.facePlaneInverseAffine t)
  have hfInj :
      Set.InjOn f (convexHull ℝ (Set.range standardTriangleVertex)) := by
    intro x hx y hy hxy
    have hxSupport : x ∈ standardTrianglePlaneComplex.support := by
      rw [standardTrianglePlaneComplex_support]
      exact hx
    have hySupport : y ∈ standardTrianglePlaneComplex.support := by
      rw [standardTrianglePlaneComplex_support]
      exact hy
    let xp : standardTrianglePlaneComplex.support := ⟨x, hxSupport⟩
    let yp : standardTrianglePlaneComplex.support := ⟨y, hySupport⟩
    let X : R.refined.ClosedFace t :=
      (R.refined.facePlaneHomeomorph t).symm xp
    let Y : R.refined.ClosedFace t :=
      (R.refined.facePlaneHomeomorph t).symm yp
    have hXval :
        X.1.1 = R.refined.facePlaneInverseAffine t x := by
      simpa only [X, xp] using
        R.refined.facePlaneHomeomorph_symm_val t xp
    have hYval :
        Y.1.1 = R.refined.facePlaneInverseAffine t y := by
      simpa only [Y, yp] using
        R.refined.facePlaneHomeomorph_symm_val t yp
    have hRX : (R.homeo X.1).1 = f x := by
      rw [ha X.1 X.2]
      change a X.1.1 = a (R.refined.facePlaneInverseAffine t x)
      rw [hXval]
    have hRY : (R.homeo Y.1).1 = f y := by
      rw [ha Y.1 Y.2]
      change a Y.1.1 = a (R.refined.facePlaneInverseAffine t y)
      rw [hYval]
    have hRXY : R.homeo X.1 = R.homeo Y.1 := by
      apply Subtype.ext
      rw [hRX, hRY]
      exact hxy
    have hXY : X = Y := by
      apply Subtype.ext
      exact R.homeo.injective hRXY
    have hplane :=
      congrArg (R.refined.facePlaneHomeomorph t) hXY
    have hxySub : xp = yp := by
      simpa only [X, Y,
        (R.refined.facePlaneHomeomorph t).apply_symm_apply] using hplane
    exact congrArg Subtype.val hxySub
  have hfin :
      AffineIndependent ℝ (f ∘ standardTriangleVertex) :=
    affineIndependent_comp_of_injOn_convexHull standardTriangleVertex
      standardTriangleVertex_affineIndependent f hfInj
  apply (affineIndependent_equiv (R.refined.faceVertexEquiv t)).mp
  convert hfin using 1
  funext i
  change
    (R.homeo
        (R.refined.facePoint t (R.refined.faceVertexEquiv t i))).1 =
      f (standardTriangleVertex i)
  rw [ha _ (R.refined.facePoint_mem_faceCarrier t _)]
  change
    a (R.refined.facePoint t (R.refined.faceVertexEquiv t i)).1 =
      a (R.refined.facePlaneInverseAffine t (standardTriangleVertex i))
  rw [R.refined.facePlaneInverseAffine_standardVertex,
    R.refined.facePoint_val]
  rfl
theorem IntrinsicTwoComplex.mem_convexHull_unitVectors_of_mem_faceCarrier
    (K : IntrinsicTwoComplex) (b : Finset K.Vertex)
    (x : K.realization) (hx : x ∈ K.faceCarrier b) :
    x.1 ∈ convexHull ℝ
      (((b.image fun v ↦ Pi.single v 1 : Finset (K.Vertex → ℝ))) :
        Set (K.Vertex → ℝ)) := by
  classical
  have hsum : ∑ v ∈ b, x.1 v = 1 := by
    calc
      ∑ v ∈ b, x.1 v = ∑ v, x.1 v :=
        Finset.sum_subset (Finset.subset_univ b)
          (fun v _ hv ↦ hx v hv)
      _ = 1 := x.2.1.2
  have hcenter :
      b.centerMass x.1 (fun v ↦ Pi.single v 1) = x.1 := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ b
    · rw [Finset.sum_eq_single w]
      · simp
      · intro v hv hvw
        simp [hvw]
      · simp [hw]
    · rw [hx w hw]
      apply Finset.sum_eq_zero
      intro v hv
      have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
      simp [hvw]
  rw [← hcenter]
  apply Finset.centerMass_mem_convexHull b
  · exact fun v _ ↦ x.2.1.1 v
  · rw [hsum]
    norm_num
  · intro v hv
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
theorem boundaryFacewiseRegular_refine
    {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    (T : PartialTriangulation S) (hboundary : T.BoundaryFacewiseRegular)
    (R : T.toIntrinsic.Subdivision) :
    (T.refine R).BoundaryFacewiseRegular := by
  classical
  intro t ht
  change Finset R.refined.Vertex at t
  change t ∈ R.refined.faces at ht
  obtain ⟨u, hu, htu⟩ := R.subordinate t ht
  obtain ⟨b, hbu, hbcard, hb⟩ := hboundary u hu
  let q : t → T.toIntrinsic.realization :=
    fun v ↦ R.homeo
      (R.refined.facePoint (⟨t, ht⟩ : R.refined.Face) v)
  let d : Finset t :=
    Finset.univ.filter fun v ↦ q v ∈ T.toIntrinsic.faceCarrier b
  let vertexEmbedding : t ↪ R.refined.Vertex :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let b' : Finset R.refined.Vertex := d.map vertexEmbedding
  have hb't : b' ⊆ t := by
    intro v hv
    obtain ⟨w, hwd, rfl⟩ := Finset.mem_map.mp hv
    exact w.2
  have hdcard : d.card ≤ 2 := by
    by_contra hd
    have htcard : Fintype.card t = 3 := by
      rw [Fintype.card_coe, R.refined.faces_card t ht]
    have hdle : d.card ≤ Fintype.card t := by
      calc
        d.card ≤ (Finset.univ : Finset t).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card t := Finset.card_univ
    have hdcard3 : d.card = 3 := by omega
    have hdeq : d = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa only [Finset.card_univ] using (show Fintype.card t ≤ d.card by omega))
    have hall (v : t) : q v ∈ T.toIntrinsic.faceCarrier b := by
      have hvd : v ∈ d := by rw [hdeq]; simp
      exact (Finset.mem_filter.mp hvd).2
    let B : Finset (T.toIntrinsic.Vertex → ℝ) :=
      b.image fun v ↦ Pi.single v 1
    have hspan :
        Set.range (fun v : t ↦ (q v).1) ⊆
          affineSpan ℝ (B : Set (T.toIntrinsic.Vertex → ℝ)) := by
      rintro z ⟨v, rfl⟩
      apply convexHull_subset_affineSpan
        (B : Set (T.toIntrinsic.Vertex → ℝ))
      exact
        IntrinsicTwoComplex.mem_convexHull_unitVectors_of_mem_faceCarrier
          T.toIntrinsic b (q v) (hall v)
    have hAI :
        AffineIndependent ℝ
          (fun v : t ↦
            (R.homeo
              (R.refined.facePoint
                (⟨t, ht⟩ : R.refined.Face) v)).1) :=
      IntrinsicTwoComplex.Subdivision.affineIndependent_vertexImages R
        (⟨t, ht⟩ : R.refined.Face)
    let A : Finset (T.toIntrinsic.Vertex → ℝ) :=
      Finset.univ.image fun v : t ↦ (q v).1
    have hqInjective : Function.Injective (fun v : t ↦ (q v).1) :=
      hAI.injective
    let toA : t → A := fun v ↦
      ⟨(q v).1, Finset.mem_image.mpr
        ⟨v, Finset.mem_univ _, rfl⟩⟩
    have htoAInjective : Function.Injective toA := by
      intro v w hvw
      apply hqInjective
      exact congrArg
        (fun z : A ↦ (z : T.toIntrinsic.Vertex → ℝ)) hvw
    have htoASurjective : Function.Surjective toA := by
      rintro ⟨z, hz⟩
      obtain ⟨v, _, hvz⟩ := Finset.mem_image.mp hz
      refine ⟨v, Subtype.ext ?_⟩
      exact hvz
    let e : t ≃ A :=
      Equiv.ofBijective toA ⟨htoAInjective, htoASurjective⟩
    have hAI' : AffineIndependent ℝ
        ((↑) : A → (T.toIntrinsic.Vertex → ℝ)) := by
      apply (affineIndependent_equiv e).mp
      convert hAI using 1
      funext v
      rfl
    have hAspan :
        (A : Set (T.toIntrinsic.Vertex → ℝ)) ⊆
          affineSpan ℝ (B : Set (T.toIntrinsic.Vertex → ℝ)) := by
      intro z hz
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      exact hspan ⟨v, rfl⟩
    have hcardAB : A.card ≤ B.card :=
      hAI'.card_le_card_of_subset_affineSpan hAspan
    have hAcard : A.card = Fintype.card t := by
      change
        (Finset.univ.image fun v : t ↦ (q v).1).card =
          Fintype.card t
      rw [Finset.card_image_iff.mpr hqInjective.injOn,
        Finset.card_univ]
    have hcardle : Fintype.card t ≤ B.card := hAcard ▸ hcardAB
    have hBcard : B.card ≤ b.card := Finset.card_image_le
    omega
  have hb'card : b'.card ≤ 2 := by
    simpa only [b', Finset.card_map] using hdcard
  refine ⟨b', hb't, hb'card, ?_⟩
  intro x hxt
  change R.refined.realization at x
  change x ∈ R.refined.faceCarrier t at hxt
  obtain ⟨a, ha⟩ := R.affineOnFace t ht
  have hsum : ∑ v : t, x.1 v.1 = 1 :=
    R.refined.sum_face_coords (⟨t, ht⟩ : R.refined.Face) x hxt
  have hsource :
      (R.homeo x).1 =
        ∑ v : t, x.1 v.1 • (q v).1 := by
    calc
      (R.homeo x).1 = a x.1 := ha x hxt
      _ = a (Finset.univ.affineCombination ℝ
          (fun v : t ↦
            (R.refined.facePoint
              (⟨t, ht⟩ : R.refined.Face) v).1)
          (fun v : t ↦ x.1 v.1)) := by
        rw [R.refined.face_affineCombination_eq
          (⟨t, ht⟩ : R.refined.Face) x hxt]
      _ = Finset.univ.affineCombination ℝ
          (a ∘ fun v : t ↦
            (R.refined.facePoint
              (⟨t, ht⟩ : R.refined.Face) v).1)
          (fun v : t ↦ x.1 v.1) :=
        Finset.map_affineCombination _ _ _ hsum a
      _ = ∑ v : t, x.1 v.1 • (q v).1 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
        apply Finset.sum_congr rfl
        intro v hv
        change
          x.1 v.1 •
              a (R.refined.facePoint
                (⟨t, ht⟩ : R.refined.Face) v).1 =
            x.1 v.1 • (q v).1
        congr 1
        exact (ha _
          (R.refined.facePoint_mem_faceCarrier
            (⟨t, ht⟩ : R.refined.Face) v)).symm
  have hboundaryOld :=
    hb (R.homeo x) (htu x hxt)
  change
    T.embed (R.homeo x) ∈
        (modelWithCornersEuclideanHalfSpace 2).boundary S ↔
      ∀ v ∉ b', x.1 v = 0
  refine hboundaryOld.trans ?_
  change
    (∀ k ∉ b, (R.homeo x).1 k = 0) ↔
      ∀ v ∉ b', x.1 v = 0
  constructor
  · intro hx v hvb'
    by_cases hvt : v ∈ t
    · let vt : t := ⟨v, hvt⟩
      have hvd : vt ∉ d := by
        intro hvd
        apply hvb'
        exact Finset.mem_map.mpr ⟨vt, hvd, rfl⟩
      have hqNot : q vt ∉ T.toIntrinsic.faceCarrier b := by
        intro hq
        exact hvd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      rw [T.toIntrinsic.mem_faceCarrier_iff] at hqNot
      simp only [not_forall] at hqNot
      obtain ⟨k, hkb, hqk⟩ := hqNot
      have hsumk :
          ∑ w : t, x.1 w.1 * (q w).1 k = 0 := by
        rw [← hx k hkb, hsource]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm :
          x.1 vt.1 * (q vt).1 k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun w hw ↦ mul_nonneg (x.2.1.1 w.1)
            ((q w).2.1.1 k))).mp hsumk vt (Finset.mem_univ _)
      exact (mul_eq_zero.mp hterm).resolve_right hqk
    · exact hxt v hvt
  · intro hx k hkb
    rw [hsource]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hvd : v ∈ d
    · have hqCarrier := (Finset.mem_filter.mp hvd).2
      rw [hqCarrier k hkb, mul_zero]
    · have hvb' : v.1 ∉ b' := by
        intro hvmap
        obtain ⟨w, hwd, hwv⟩ := Finset.mem_map.mp hvmap
        have hwEq : w = v := Subtype.ext hwv
        exact hvd (hwEq ▸ hwd)
      rw [hx v.1 hvb', zero_mul]
end PartialTriangulation
end LeanEval.Topology.ClassificationOfSurfaces.Moise


open Set Function _root_.Topology
open LeanEval.Topology.ClassificationOfSurfaces LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace ChartExterior
abbrev X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
  {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ j ∉ t, x j = 0}

abbrev On {V : Type} [Fintype V] {F : Finset (Finset V)} (t : Finset V) (x : X V F) :=
  ∀ j ∉ t, x.1 j = 0

abbrev Reg {M V : Type} [Fintype V] (B : Set M) (F : Finset (Finset V)) (e : X V F → M) :=
  ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (e x ∈ B ↔ On d x)

theorem split_at_collar (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    {I : Type} [Fintype I] [DecidableEq I] (T : Finset (Finset I)) (u : X I T → M)
    (H O : Set M) (hc : ∀ t ∈ T, t.card = 3) (hu : IsEmbedding u)
    (hreg : Reg ((modelWithCornersEuclideanHalfSpace 2).boundary M) T u)
    (hH : IsClosed H) (hO : IsOpen O) (hsub : H ⊆ O) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C G : Finset (Finset V)) (e : X V (C ∪ G) → M),
      Disjoint C G ∧ (∀ t ∈ C ∪ G, t.card = 3) ∧ IsEmbedding e ∧ range e = range u ∧
      Reg ((modelWithCornersEuclideanHalfSpace 2).boundary M) (C ∪ G) e ∧
      (∀ t ∈ C, ∀ x, On t x → e x ∉ H) ∧ (∀ t ∈ G, ∀ x, On t x → e x ∈ O) := by
  classical
  let P : PartialTriangulation M := { Vertex := I, faces := T, faces_card := hc, embed := u, isEmbedding := hu }
  let K := P.toIntrinsic
  let cover (b : Bool) : Set K.realization := if b then u ⁻¹' O else u ⁻¹' Hᶜ
  have hcov (b) : IsOpen (cover b) := by
    cases b
    · exact hH.isOpen_compl.preimage hu.continuous
    · exact hO.preimage hu.continuous
  have hall : (univ : Set K.realization) ⊆ ⋃ b, cover b := by
    intro x _
    by_cases hx : u x ∈ H
    · exact Set.mem_iUnion.mpr ⟨true, hsub hx⟩
    · exact Set.mem_iUnion.mpr ⟨false,hx⟩
  obtain ⟨R,hR⟩ := K.exists_subdivision_subordinate_openCover cover hcov hall
  let L := P.refine R
  let keep (s : Finset L.Vertex) := ∀ x ∈ R.refined.faceCarrier s, L.embed x ∈ O
  let G := L.faces.filter keep
  let C := L.faces.filter (fun s ↦ ¬keep s)
  have hsplit : C ∪ G = L.faces := by ext s; simp [C,G]; tauto
  have hdom : X L.Vertex (C ∪ G) = X L.Vertex L.faces := congrArg (X L.Vertex) hsplit
  let h := Homeomorph.setCongr hdom
  let e := L.embed ∘ h
  refine ⟨L.Vertex,L.vertexFintype,L.vertexDecidableEq,C,G,e,?_,?_,L.isEmbedding.comp h.isEmbedding,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun s hc hg ↦ (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hg).2
  · simpa only [hsplit] using L.faces_card
  · change range (L.embed ∘ h) = range u
    erw [Set.range_comp, h.surjective.range_eq,Set.image_univ]
    change range (u ∘ R.homeo) = range u
    erw [Set.range_comp,R.homeo.surjective.range_eq,Set.image_univ]
  · intro t ht
    obtain ⟨d,hd,hc,hb⟩ := P.boundaryFacewiseRegular_refine hreg R t (hsplit ▸ ht)
    exact ⟨d,hd,hc,fun x hx ↦ hb (h x) hx⟩
  · intro t ht x hx
    obtain ⟨ht',hno⟩ := Finset.mem_filter.mp ht
    obtain ⟨b,hb⟩ := hR t ht'
    cases b
    · exact hb (h x) hx
    · exact (hno hb).elim
  · intro t ht x hx
    exact (Finset.mem_filter.mp ht).2 (h x) hx

end ChartExterior

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro M top ch
  dsimp only
  intro I fi de T u H O
  exact ChartExterior.split_at_collar M T u H O
