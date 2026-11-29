import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1
import Mathlib

/-!
# Describe a triangulated surface by signed triangular disks
Adapted from mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32.
Copyright (c) 2026 ClassificationOfSurfaces contributors. Licensed under Apache-2.0.
-/

/- ClassificationOfSurfaces.Moise.GeometricTriangulation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
def GeometricRealization (V : Type*) [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
namespace GeometricFace
variable {V : Type*} [Fintype V] [DecidableEq V]
end GeometricFace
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
def IsStrongVertexStarConnected (faces : Finset (Finset Vertex)) : Prop :=
  ∀ (v : Vertex) (f g : Face faces), v ∈ f.1 → v ∈ g.1 →
    Relation.ReflTransGen (FaceAdjacentAtVertex faces v) f g
section Geometric
variable [Fintype Vertex]
end Geometric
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
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
abbrev SurfaceIncidence : Prop :=
  TriangleFamily.SurfaceIncidence T.faces
abbrev realization : Set (T.Vertex → ℝ) :=
  GeometricRealization T.Vertex T.faces
include T in
theorem t2Space : T2Space S :=
  Topology.IsEmbedding.t2Space (Homeomorph.isEmbedding T.homeo.symm)
theorem faces_nonempty [Nonempty S] : T.faces.Nonempty := by
  let s : S := Classical.choice inferInstance
  rcases (T.homeo.symm s).2.2 with ⟨t, ht, _⟩
  exact ⟨t, ht⟩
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

/- ClassificationOfSurfaces.Moise.PlaneComplex -/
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
def cells : Finset (Finset K.Vertex) :=
  K.simplexes.filter fun s => s.card = 3
def IsPure2 : Prop :=
  ∀ s ∈ K.simplexes, ∃ t ∈ K.simplexes, s ⊆ t ∧ t.card = 3
end PlaneComplex
namespace TriangleMesh
variable (M : TriangleMesh)
end TriangleMesh
namespace PlaneComplex
variable (K : PlaneComplex)
end PlaneComplex
namespace IsAffineOn
end IsAffineOn
namespace IsPLOn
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
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.LineSubdivision -/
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
namespace affineCutPoint
variable (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane)
end affineCutPoint
namespace TriangleMesh
variable (M : TriangleMesh) (f : Plane →ᵃ[ℝ] ℝ)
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
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.ConeExtension -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open Filter
open scoped Pointwise Topology
theorem IsTriangle.infinite_interior {C : Set Plane} (hC : IsTriangle C) :
    (interior C).Infinite := by
  obtain ⟨p, hp, rfl⟩ := hC
  have hspan : affineSpan ℝ (Set.range p) = ⊤ :=
    (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [Plane])
  have hne : (interior (convexHull ℝ (Set.range p))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  obtain ⟨c, hc⟩ := hne
  have hp01 : p 0 ≠ p 1 := hp.injective.ne (by decide)
  let q := if p 0 = c then p 1 else p 0
  have hqc : q ≠ c := by
    dsimp [q]
    split_ifs with h
    · intro h1
      exact hp01 (h.trans h1.symm)
    · exact h
  have hqC : q ∈ convexHull ℝ (Set.range p) := by
    apply subset_convexHull ℝ
    dsimp [q]
    split_ifs <;> exact Set.mem_range_self _
  let m := midpoint ℝ c q
  have hmopen : m ∈ openSegment ℝ c q := midpoint_mem_openSegment c q
  have hm : m ∈ interior (convexHull ℝ (Set.range p)) :=
    (convex_convexHull ℝ (Set.range p)).openSegment_interior_self_subset_interior hc hqC hmopen
  have hmc : m ≠ c := by
    intro h
    have ht : (2 : ℝ)⁻¹ = 0 := by
      apply AffineMap.lineMap_injective ℝ hqc.symm
      simpa [m, midpoint] using h
    norm_num at ht
  exact (convex_convexHull ℝ (Set.range p)).interior.isPreconnected.infinite_of_nontrivial
    ⟨c, hc, m, hm, fun h => hmc h.symm⟩
theorem IsTriangle.convex {C : Set Plane} (hC : IsTriangle C) : Convex ℝ C := by
  obtain ⟨p, -, rfl⟩ := hC
  exact convex_convexHull ℝ (Set.range p)
namespace PlaneComplex
variable (K : PlaneComplex)
end PlaneComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.NoRetraction -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open scoped Pointwise unitInterval
abbrev ClosedUnitDisk := Metric.closedBall (0 : ℂ) 1
def circleToClosedUnitDisk (z : Circle) : ClosedUnitDisk :=
  ⟨z, by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Circle.norm_coe]⟩
theorem continuous_circleToClosedUnitDisk : Continuous circleToClosedUnitDisk := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val
theorem no_retraction_closedUnitDisk :
    ¬ ∃ r : ClosedUnitDisk → Circle,
      Continuous r ∧ ∀ z : Circle, r (circleToClosedUnitDisk z) = z := by
  rintro ⟨r, hr, hretract⟩
  letI : ContractibleSpace ClosedUnitDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  letI : LocallyPathConnectedSpace ClosedUnitDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let f : C(ClosedUnitDisk, Circle) := ⟨r, hr⟩
  let center : ClosedUnitDisk := ⟨0, by simp⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f center)
  obtain ⟨F, hF, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f center e₀ he₀
  have hFlifts : Circle.exp ∘ F = f := hF.2
  let γ : C(I, Circle) :=
    ⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)), by fun_prop⟩
  let Γ : C(I, ℝ) :=
    ⟨fun t => F (circleToClosedUnitDisk (γ t)),
      F.continuous.comp (continuous_circleToClosedUnitDisk.comp γ.continuous)⟩
  let Λ : C(I, ℝ) :=
    ⟨fun t => Γ 0 + 2 * Real.pi * (t : ℝ), by fun_prop⟩
  have hΓlift : Circle.exp ∘ Γ = γ := by
    funext t
    change Circle.exp (F (circleToClosedUnitDisk (γ t))) = γ t
    rw [show Circle.exp (F (circleToClosedUnitDisk (γ t))) =
      f (circleToClosedUnitDisk (γ t)) by exact congrFun hFlifts _]
    exact hretract (γ t)
  have hΛlift : Circle.exp ∘ Λ = γ := by
    funext t
    change Circle.exp (Γ 0 + 2 * Real.pi * (t : ℝ)) =
      Circle.exp (2 * Real.pi * (t : ℝ))
    rw [Circle.exp_add]
    have hΓ0 : Circle.exp (Γ 0) = 1 := by
      have h := congrFun hΓlift 0
      simpa [γ] using h
    rw [hΓ0, one_mul]
  have hΓ0 : Γ 0 = Λ 0 := by simp [Λ]
  have hΓeq : Γ = Circle.isCoveringMap_exp.liftPath γ (Γ 0) (by
      simpa using (congrFun hΓlift 0).symm) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' (by
      simpa using (congrFun hΓlift 0).symm)).mpr ⟨hΓlift, rfl⟩
  have hΛeq : Λ = Circle.isCoveringMap_exp.liftPath γ (Γ 0) (by
      simpa using (congrFun hΓlift 0).symm) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' (by
      simpa using (congrFun hΓlift 0).symm)).mpr ⟨hΛlift, hΓ0.symm⟩
  have hend : Γ 1 = Λ 1 := by rw [hΓeq, hΛeq]
  have hloop : Γ 1 = Γ 0 := by
    change F (circleToClosedUnitDisk (γ 1)) = F (circleToClosedUnitDisk (γ 0))
    congr 2
    apply Subtype.ext
    simp [γ]
  rw [hloop] at hend
  have hend' : Γ 0 = Γ 0 + 2 * Real.pi := by simp [Λ] at hend
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  apply hpi
  linarith
noncomputable abbrev planeComplexIsometry : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm
noncomputable def circleToPlaneClosedUnitBall (z : Circle) : Metric.closedBall (0 : Plane) 1 :=
  ⟨planeComplexIsometry.symm z, by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩
noncomputable def planeUnitSphereToCircle (x : Metric.sphere (0 : Plane) 1) : Circle :=
  ⟨planeComplexIsometry x, by
    exact show planeComplexIsometry (x : Plane) ∈ Metric.sphere (0 : ℂ) 1 from
      mem_sphere_zero_iff_norm.mpr (by
        rw [LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp x.2)⟩
@[simp] theorem planeUnitSphereToCircle_circleToPlaneClosedUnitBall (z : Circle) :
    planeUnitSphereToCircle
      ⟨(circleToPlaneClosedUnitBall z : Plane), by
        rw [mem_sphere_zero_iff_norm]
        change ‖planeComplexIsometry.symm (z : ℂ)‖ = 1
        rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩ = z := by
  apply Subtype.ext
  exact planeComplexIsometry.apply_symm_apply z
theorem continuous_planeUnitSphereToCircle : Continuous planeUnitSphereToCircle := by
  apply Continuous.subtype_mk
  exact planeComplexIsometry.continuous.comp continuous_subtype_val
noncomputable def complexDiskToPlaneClosedUnitBall
    (z : ClosedUnitDisk) : Metric.closedBall (0 : Plane) 1 :=
  ⟨planeComplexIsometry.symm z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [dist_zero_right] using Metric.mem_closedBall.mp z.2⟩
theorem continuous_complexDiskToPlaneClosedUnitBall :
    Continuous complexDiskToPlaneClosedUnitBall := by
  apply Continuous.subtype_mk
  exact planeComplexIsometry.symm.continuous.comp continuous_subtype_val
theorem no_retraction_planeClosedUnitBall :
    ¬ ∃ r : Metric.closedBall (0 : Plane) 1 → Metric.sphere (0 : Plane) 1,
      Continuous r ∧
        ∀ z : Metric.sphere (0 : Plane) 1,
          r ⟨z.1, Metric.mem_closedBall.mpr z.2.le⟩ = z := by
  rintro ⟨r, hr, hretract⟩
  apply no_retraction_closedUnitDisk
  let r' : ClosedUnitDisk → Circle := fun z =>
    planeUnitSphereToCircle (r (complexDiskToPlaneClosedUnitBall z))
  refine ⟨r', ?_, ?_⟩
  · exact continuous_planeUnitSphereToCircle.comp
      (hr.comp continuous_complexDiskToPlaneClosedUnitBall)
  · intro z
    let zp : Metric.sphere (0 : Plane) 1 :=
      ⟨planeComplexIsometry.symm z, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩
    change planeUnitSphereToCircle (r ⟨zp.1, Metric.mem_closedBall.mpr zp.2.le⟩) = z
    rw [hretract zp]
    exact planeUnitSphereToCircle_circleToPlaneClosedUnitBall z
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Topology.InvarianceOfDomain -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain
open MeasureTheory Metric Set ContinuousLinearMap LinearMap Topology Polynomial
variable {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (E) in
class BrouwerFixedPoint : Prop where
  brouwer_fixed_point (f : (closedBall (0 : E) 1) → (closedBall 0 1))
    (hf : Continuous f) : ∃ x, f x = x
theorem differentiable_approx_of_continuous {δ : ℝ} (hδ : 0 < δ) {U : Set E}
    (hUcompact : IsCompact U) (G : E → E) (hG_cont : Continuous G) [Nontrivial E] :
    ∃ (P : C(E, E)), Differentiable ℝ P ∧ ∀ y ∈ U, ‖P y - G y‖ < δ := by
  let basis := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  let coord (i : Fin n) : C(E, ℝ) :=
    { toFun := fun x => basis.toBasis.equivFunL x i
      continuous_toFun := by fun_prop}
  have hcoord_diff (i : Fin n) : Differentiable ℝ (coord i) :=
    ((ContinuousLinearMap.proj i).comp
    (basis.toBasis.equivFunL : E →L[ℝ] (Fin n → ℝ))).differentiable
  let generator : Set C(E, ℝ) := Set.range coord
  have hgen_diff : ∀ f ∈ generator, Differentiable ℝ f := by
    rintro _ ⟨i, rfl⟩
    exact hcoord_diff i
  let A : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ generator
  have hA_diff : ∀ f ∈ A, Differentiable ℝ f := by
    let D : Subalgebra ℝ C(E, ℝ) :=
      { carrier := {f | Differentiable ℝ f}
        zero_mem' := differentiable_const 0
        one_mem' := differentiable_const 1
        add_mem' := fun hf hg => hf.add hg
        mul_mem' := fun hf hg => hf.mul hg
        algebraMap_mem' := fun r => differentiable_const r }
    have hA_sub : A ≤ D := Algebra.adjoin_le hgen_diff
    exact fun f hf => hA_sub hf
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    have hequiv: basis.toBasis.equivFunL x ≠ basis.toBasis.equivFunL y := by simpa
    obtain ⟨i, hi⟩ : ∃ i : (Fin n), basis.toBasis.equivFunL x i ≠ basis.toBasis.equivFunL y i := by
      contrapose! hequiv
      ext i
      exact (hequiv i)
    have hf_mem : coord i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    exact ⟨coord i, Set.mem_image_of_mem (fun f ↦ f.1) hf_mem, hi⟩
  let G_i (i : Fin n) : C(E, ℝ) :=
    {toFun := fun y => basis.toBasis.equivFunL (G y) i, continuous_toFun := by fun_prop}
  let coordEquiv := basis.toBasis.equivFunL
  have hpos_symm : 0 < ‖(coordEquiv.symm : ((Fin n) → ℝ) →L[ℝ] E)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h_eq => ?_
    let w : Fin n → ℝ := fun _ => 1
    have hw : w ≠ 0 := by
      haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      intro h
      have : w i = 0 := congr_fun h i
      linarith
    have hw0 : (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) w = 0 := by
      rw [norm_eq_zero.1 h_eq.symm]
      rfl
    have hfalse : coordEquiv (coordEquiv.symm w) = coordEquiv 0 := congrArg coordEquiv hw0
    rw [coordEquiv.apply_symm_apply w, map_zero] at hfalse
    exact hw hfalse
  let C := ‖(coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E)‖
  let ε' := δ / (2 * C)
  have hε' : 0 < ε' := div_pos (hδ) (mul_pos zero_lt_two hpos_symm)
  have approx (i : Fin n) :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    hAsep (G_i i) hUcompact hε'
  choose p_i hp_i using approx
  let P : C(E, E) :=
    { toFun := fun y => basis.toBasis.equivFunL.symm (fun i => (p_i i : C(E, ℝ)) y),
      continuous_toFun := by fun_prop}
  have hP_bound : ∀ y ∈ U , ‖P y - G y‖ < δ := by
    intro y hy
    let v : Fin n → ℝ := fun i => (p_i i : C(E, ℝ)) y - (basis.toBasis.equivFunL (G y)) i
    have hv i : |v i| < ε' := by
      grind only [ContinuousMap.coe_mk, Real.norm_eq_abs, (hp_i i).2 y hy]
    have hnorm_v : ‖v‖ < ε' := by rw [pi_norm_lt_iff hε']; exact fun i => hv i
    have hP_eq : P y - G y = coordEquiv.symm v := by
      apply coordEquiv.injective
      rw [map_sub, coordEquiv.apply_symm_apply]
      ext i
      change
        (coordEquiv (coordEquiv.symm (fun j => (p_i j : C(E, ℝ)) y)) - coordEquiv (G y)) i =
          (fun j => (p_i j : C(E, ℝ)) y - coordEquiv (G y) j) i
      rw [coordEquiv.apply_symm_apply]
      rfl
    rw [hP_eq]
    calc
      ‖coordEquiv.symm v‖
      ≤ C * ‖v‖ := le_opNorm (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) v
    _ < C * ε' := mul_lt_mul_of_pos_left hnorm_v hpos_symm
    _ = δ / 2 := by
        unfold ε'
        field_simp [ne_of_gt hpos_symm]
        exact div_self (ne_of_gt hpos_symm)
    _ < δ := half_lt_self hδ
  have hp_i_diff (i : Fin n) : Differentiable ℝ (p_i i) := hA_diff (p_i i) (hp_i i).1
  have hP_diff : Differentiable ℝ P :=
    (basis.toBasis.equivFunL.symm : (Fin n → ℝ) →L[ℝ] E).differentiable.comp
    (differentiable_pi.mpr hp_i_diff)
  use P
variable [BrouwerFixedPoint E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma stability_of_zero (f : E → E) (hf_cont : ContinuousOn f (closedBall 0 1))
    (G : C(E, E)) (hG_left_inv : ∀ x ∈ closedBall 0 1, G (f x) = x)
    (Gtilde : E → E) (hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1))
    (hbound : ∀ y ∈ f '' closedBall 0 1, ‖G y - Gtilde y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 := by
  let diff_fun : E → E := fun x => x - Gtilde (f x)
  have hMapsTo : Set.MapsTo diff_fun (closedBall 0 1) (closedBall 0 1) :=
    fun x hx => by grind [mem_closedBall_zero_iff]
  have diff_fun_cont_on : ContinuousOn diff_fun (closedBall 0 1) :=
    (continuousOn_id' _).sub (hGtilde_cont.comp hf_cont (mapsTo_image f _))
  obtain ⟨x, hx⟩ := BrouwerFixedPoint.brouwer_fixed_point
    (Set.MapsTo.restrict diff_fun (closedBall 0 1) (closedBall 0 1) hMapsTo)
    (ContinuousOn.mapsToRestrict diff_fun_cont_on hMapsTo)
  have hx_eq : diff_fun (x : E) = (x : E) := congr_arg Subtype.val hx
  grind
omit [FiniteDimensional ℝ E] [BrouwerFixedPoint E] in
private theorem radialProjection_mem_sep_union_sphere (c : E) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) {s : Set E} (hc : c ∉ s) {y : E} (hy : y ∈ s) :
    c + max (epsilon / ‖y - c‖) (1 : ℝ) • (y - c) ∈
      {z ∈ s | ‖z - c‖ ≥ epsilon} ∪ sphere c epsilon := by
  by_cases h : epsilon < ‖y - c‖
  · have hyc : 0 < ‖y - c‖ := hepsilon.trans h
    grind [max_eq_right_of_lt, one_smul, add_sub_cancel, div_lt_one hyc]
  · right
    simp only [not_lt] at h
    have hy_neq_c : c ≠ y := fun hcy ↦ hc (hcy ▸ hy)
    have hleft : 1 ≤ epsilon / ‖y - c‖ :=
      (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hy_neq_c.symm))).mpr h
    rw [max_eq_left hleft]
    simp [norm_smul, sub_ne_zero_of_ne hy_neq_c.symm, hepsilon.le]
theorem invariance_of_domain_interior (f : E → E)
    (hf_cont : ContinuousOn f (closedBall 0 1)) (hf_inj : Set.InjOn f (closedBall 0 1))
    : f 0 ∈ interior (f ''(closedBall 0 1)) := by
  cases subsingleton_or_nontrivial E
  · have himage : f '' closedBall 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    rw [himage, interior_univ]; exact Set.mem_univ _
  let FEquiv := Equiv.Set.imageOfInjOn f (closedBall 0 1) hf_inj
  let FInvCmap : C(f '' closedBall 0 1, (closedBall (0 : E) 1)) :=
  ⟨FEquiv.symm,  Continuous.continuous_symm_of_equiv_compact_to_t2 (continuous_induced_rng.mpr <|
    ContinuousOn.restrict hf_cont)⟩
  have hballimageclosed : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hf_cont).isClosed
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hballimageclosed FInvCmap
  have hG0 : G (f 0) = (0 : E) := by
    let fzero' : (f '' closedBall 0 1) := ⟨f 0, ⟨0, by simp, rfl⟩⟩
    have := congr($hG fzero')
    conv_lhs at this => simp [fzero']
    have H : (⟨f 0, ⟨0, by simp, rfl⟩⟩ : f '' closedBall 0 1) = FEquiv ⟨0, by simp⟩ :=
      Subtype.ext rfl
    simp [this, FInvCmap, fzero', H]
  let G' : C(E, E) := ⟨fun x => (G x : E), continuous_subtype_val.comp (ContinuousMap.continuous G)⟩
  have hG_eq : ∀ y (hy : y ∈ f '' closedBall 0 1), G y = FInvCmap ⟨y, hy⟩ := by
    grind [ContinuousMap.restrict_apply]
  have hG'_left_inv : ∀ x ∈ closedBall 0 1, G' (f x) = x := fun x hx =>
    (congr_arg Subtype.val (hG_eq (f x) (mem_image_of_mem f hx))).trans
    (congr_arg Subtype.val (FEquiv.symm_apply_apply ⟨x, hx⟩))
  have hStability_of_zero (Gtilde : E → E) (hGtilde : ContinuousOn Gtilde (f '' closedBall 0 1))
      (hy : ∀ y ∈ (f '' closedBall 0 1), ‖G y - Gtilde y‖ ≤ 1) :
      ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 :=
    stability_of_zero f hf_cont G' hG'_left_inv Gtilde hGtilde hy
  by_contra hnotinterior
  have hG_cont_at_f0 : ContinuousAt (fun x => (G x : E)) (f 0) := Continuous.continuousAt
    (continuous_subtype_val.comp (ContinuousMap.continuous G))
  rw [continuousAt_iff] at hG_cont_at_f0
  obtain ⟨twoε, h2εpos, h2ε1⟩ := hG_cont_at_f0 0.1 (by norm_num)
  let ε : ℝ := twoε /2
  have hε1 : ε > 0 := half_pos h2εpos
  have h2εeq : twoε = 2 * ε := by ring
  obtain ⟨c, hc1, hc2⟩ : ∃ c, dist c (f 0) < ε ∧ c ∉ f '' closedBall 0 1 := by
    rw [mem_interior] at hnotinterior
    push Not at hnotinterior
    specialize hnotinterior (ball (f 0) ε)
    simp only [isOpen_ball, mem_ball, dist_self, forall_const, imp_not_comm] at hnotinterior
    have hnotball := hnotinterior hε1
    rw [Set.not_subset] at hnotball
    obtain ⟨c, hc⟩ := hnotball
    exact ⟨c, ⟨mem_ball.mp hc.1, (Set.mem_compl_iff (f '' closedBall 0 1) c).mp hc.2⟩⟩
  have hG_small (y : E) (h : ‖y - c‖ ≤ ε) : ‖(G y : E)‖ ≤ 0.1 := by
    rw [dist_eq_norm] at hc1
    have hdist : ‖y - f 0‖ < 2 * ε := by
      have hineq := norm_add_le (y - c) (c - f 0)
      simp only [sub_add_sub_cancel] at hineq; linarith
    grind [dist_zero_right, dist_eq_norm]
  let sigma1 : Set (E) := {y ∈ f '' closedBall 0 1 | ‖y - c‖ ≥ ε}
  let sigma2 : Set (E) := sphere c ε
  let sigma := sigma1 ∪ sigma2
  have hsigma1compact : IsCompact sigma1 := by
    rw [isCompact_iff_isClosed_bounded]
    have hcompl : {y | ‖y - c‖ ≥ ε }ᶜ = ball c ε := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, mem_ball_iff_norm]
    have hopen : IsOpen {y | ‖y - c‖ ≥ ε }ᶜ := hcompl ▸ isOpen_ball
    have himgcompact := IsCompact.image_of_continuousOn (isCompact_closedBall 0 1) hf_cont
    exact ⟨(IsClosed.and hballimageclosed ({isOpen_compl := (hopen) })), Bornology.IsBounded.subset
    (IsCompact.isBounded himgcompact) (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)⟩
  have hsigmacompact : IsCompact sigma := IsCompact.union hsigma1compact (isCompact_sphere c ε)
  let Phi : (E) → (E) := fun y => c + (max (ε / ‖y - c‖) (1 : ℝ)) • (y - c)
  have hPhiimg (y : E) (hy : y ∈ f '' closedBall 0 1) : Phi y ∈ sigma := by
    simpa only [Phi, sigma, sigma1, sigma2] using
      radialProjection_mem_sep_union_sphere c hε1 hc2 hy
  have hPhicont : ContinuousOn Phi (f '' closedBall 0 1) := by
    refine ContinuousOn.add continuousOn_const (ContinuousOn.smul ?_
    (ContinuousOn.sub (continuousOn_id' (f '' closedBall 0 1)) continuousOn_const))
    rw [continuousOn_iff_continuous_restrict]
    exact Continuous.max ((Continuous.div continuous_const (Continuous.norm
    (Continuous.sub continuous_subtype_val continuous_const)))
    (fun y ↦ by
      change ‖(y : E) - c‖ ≠ 0
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro hyc
      exact hc2 (hyc ▸ y.property)))
      continuous_const
  have hGavoids : ∀ y ∈ sigma1, G y ≠ (0 : (E)) := by
    intro y hy
    by_contra hGeq
    have hG_inj_on_image : Set.InjOn G (f '' closedBall 0 1) := by
      intro x hx y hy h
      have hx_eq : G x = FInvCmap ⟨x, hx⟩ := by grind
      have hy_eq : G y = FInvCmap ⟨y, hy⟩ := by grind
      rw [hx_eq, hy_eq] at h
      exact congr_arg Subtype.val (FEquiv.symm.injective h)
    have hyeq : y = f 0 := by
      have hf0_image : f 0 ∈ f '' closedBall 0 1 := ⟨0, by simp, rfl⟩
      have heq : G y = G (f 0) := SetCoe.ext (Eq.trans hGeq hG0.symm)
      exact hG_inj_on_image hy.1 hf0_image heq
    rw [Set.mem_sep_iff, hyeq] at hy
    rw [dist_eq_norm, ← norm_neg, neg_sub] at hc1; linarith
  let normG : E → ℝ := fun y => ‖(G y : E)‖
  have hGconton : ContinuousOn G (f '' closedBall 0 1) := (ContinuousMap.continuous G).continuousOn
  have hgnormconton1 : ContinuousOn normG sigma1 :=
    ContinuousOn.norm (continuous_subtype_val.comp_continuousOn
    (ContinuousOn.mono hGconton (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)))
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ : ∃ (δ : ℝ), 0 < δ ∧ δ < 0.1 ∧ ∀ y ∈ sigma1, δ ≤ ‖(G y : E)‖ := by
    by_cases hP : sigma1.Nonempty
    · obtain ⟨z, hz, hmin⟩ := IsCompact.exists_isMinOn hsigma1compact hP hgnormconton1
      let δ := min (normG z) (0.05)
      have hδ_pos : 0 < δ := lt_min_iff.mpr ⟨norm_pos_iff.mpr (hGavoids z hz), by norm_num⟩
      have hδ_lt_0_1 : δ < 0.1 := (min_le_right _ 0.05).trans_lt (by norm_num)
      have hδ_lower : ∀ y ∈ sigma1, normG y ≥ δ := fun y hy => (min_le_left _ _).trans (hmin hy)
      exact ⟨δ, hδ_pos, hδ_lt_0_1, hδ_lower⟩
    · exact ⟨0.05, by norm_num, by norm_num, fun y hy ↦ False.elim (hP ⟨y, hy⟩)⟩
  obtain ⟨P, hP_diff, hP_bound⟩ :=
    differentiable_approx_of_continuous hδ1 hsigmacompact (fun (y : E) => (G y : E)) (by fun_prop)
  have h0_notin_image : (0 : E) ∉ P '' sigma1 := by
    rintro ⟨y, hy, h⟩
    have hG : ‖(G y : E)‖ ≥ δ := hδ3 y hy
    have hP : ‖P y - G y‖ < δ := hP_bound y (Set.subset_union_left hy)
    simp only [h, _root_.zero_sub, norm_neg] at hP
    linarith
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have hP_image_null : volume (P '' (sphere c ε)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hP_diff.differentiableOn
    (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume c (ne_of_gt hε1))
  obtain ⟨v, hvnorm, hv1, hv2⟩ : ∃ (v : E), ‖v‖ < δ ∧ ¬ v ∈ P '' sigma1 ∧ ¬ v ∈ P '' sigma2 := by
    obtain hsigma1empty | hsigma1nonempty := sigma1.eq_empty_or_nonempty
    · have hball_pos := measure_ball_pos volume (0 : E) hδ1
      have hnot_subset2 : ¬ (ball 0 δ ⊆ P '' sigma2) := by
        intro hsub
        have : volume (ball (0 : E) δ) ≤ volume (P '' sigma2) := measure_mono hsub
        rw [show volume (P '' sigma2) = 0 by simpa [sigma2] using hP_image_null] at this
        exact (not_lt_of_ge this) (measure_ball_pos volume (0 : E) hδ1)
      rcases Set.not_subset.1 hnot_subset2 with ⟨v, hv_in_ball, hv_notin_sigma2⟩
      exact ⟨v, mem_ball_zero_iff.mp hv_in_ball, by simp [hsigma1empty], hv_notin_sigma2⟩
    have hP_cont : ContinuousOn (fun v => ‖P v‖) sigma1 := by fun_prop
    let ⟨d, _, hd⟩ := IsCompact.exists_isMinOn hsigma1compact hsigma1nonempty hP_cont
    let k := min ‖P d‖ δ
    obtain ⟨v, hvnorm, hv1⟩ : ∃ a ∈ ball 0 k, a ∉ P '' sphere c ε := by
      rw [← Set.not_subset]
      intro hsub
      have : volume (ball (0 : E) k) ≤ 0 := by rw [← hP_image_null]; exact measure_mono hsub
      exact LT.lt.false (lt_of_lt_of_le (measure_ball_pos volume (0 : E)
        (lt_min_iff.mpr ⟨by simp only [norm_pos_iff, ne_eq]; grind, hδ1⟩)) this)
    refine ⟨v, ⟨by linarith [mem_ball_zero_iff.mp hvnorm, min_le_right ‖P d‖ δ],
      ⟨fun hin1 => ?_, fun hin2 ↦ hv1 hin2⟩⟩⟩
    rcases hin1 with ⟨x, hx, rfl⟩
    linarith [(isMinOn_iff.mp hd) x hx, mem_ball_zero_iff.mp hvnorm, min_le_left ‖P d‖ δ]
  let P' : C(E, E) := {toFun := fun y => P y - v, continuous_toFun:= by fun_prop}
  have hv_notin_sigma : v ∉ P '' sigma := by grind
  let Gtilde : E → E := fun y => P' (Phi y)
  have hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1) :=
    (ContinuousMap.continuous P').comp_continuousOn hPhicont
  have hGtilde_nonzero : ∀ y ∈ f '' closedBall 0 1, (P' ∘ Phi) y ≠ 0 :=
    fun y hy h_eq => (hv_notin_sigma) ⟨Phi y, hPhiimg y hy, sub_eq_zero.mp h_eq⟩
  have hpeturb_bound : ∀ y ∈ f '' (closedBall (0 : E) 1), ‖G y - Gtilde y‖ ≤ 1 := by
    intro y hy
    by_cases hP : ε < ‖y - c‖
    ·
      have hPhi : Phi y = y := by
        have hright : ε / ‖y - c‖ < 1 := by
          have hyc : 0 < ‖y - c‖ := by linarith
          rwa [div_lt_one hyc]
        simp [Phi, max_eq_right_of_lt hright]
      simp only [hPhi, Gtilde]
      calc
        ‖G y - P' y‖ = ‖G y - (P y - v)‖ := rfl
        _ ≤ _ := by grw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_le, norm_sub_rev,
          hP_bound y (Or.inl ⟨hy, le_of_lt hP⟩), add_comm, hvnorm]
        _ ≤ _ := by linarith
    ·
      simp only [not_lt] at hP
      have hy_neq_c : c ≠ y := by grind
      have hleft : 1 ≤ ε / ‖y - c‖ :=
        (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy_neq_c)))).mpr hP
      have hPhi : Phi y = c + (ε / ‖y - c‖) • (y - c) := by grind [max_eq_left]
      have hyimg : Phi y ∈ sphere c ε := by
        simp [hPhi, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          (sub_ne_zero_of_ne (Ne.symm hy_neq_c)), hε1.le]
      have hP_approx_le : ‖P (Phi y)‖ ≤ ‖(G (Phi y) : E)‖ + δ := by
        linarith [norm_sub_rev (P (Phi y)) (G (Phi y) : E), hP_bound (Phi y) (Or.inr hyimg),
        norm_le_norm_add_norm_sub' (P (Phi y)) (G (Phi y))]
      have hG_phi_small : ‖(G (Phi y) : E)‖ ≤ 0.1 := by
        rw [dist_eq_norm] at hc1
        have hdist : ‖Phi y - f 0‖ < 2 * ε := calc
          ‖Phi y - f 0‖  ≤ ‖Phi y - c‖ + ‖c - f 0‖ := by grw [← sub_add_sub_cancel,norm_add_le]
          _ = ε + ‖c - f 0‖ := by rw [mem_sphere_iff_norm.mp hyimg]
          _ < ε + ε := add_lt_add_right hc1 ε
          _ = 2 * ε := by ring
        rw [← h2εeq, ← dist_eq_norm] at hdist
        grind [h2ε1 hdist, dist_zero_right]
      specialize hG_small y hP
      calc
        ‖G y - P' (Phi y)‖
          = ‖G y - (P (Phi y) - v)‖ := rfl
        _ ≤ ‖(G y : E)‖ + ‖P (Phi y)‖ + ‖v‖ := by grw [sub_sub_eq_add_sub, add_sub_right_comm,
          norm_add_le, norm_sub_le]
        _ ≤ _ := by linarith
  obtain ⟨y, hy1, hy2⟩ := (((hStability_of_zero)) Gtilde hGtilde_cont) hpeturb_bound
  exact hGtilde_nonzero y hy1 hy2
theorem invariance_of_domain_open_map (f : E → E) (U : Set E) (hU : IsOpen U)
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, hfx⟩
  rw [isOpen_iff] at hU
  have hclosedball: ∀ x' ∈ U, ∃ ε' > 0, closedBall x' ε' ⊆ U := by
    intro x' hx'
    obtain ⟨ε, hε, hball⟩ := hU x' hx'
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (div_two_lt_of_pos hε)).trans hball⟩
  obtain ⟨ε, hε , hclosedball⟩ := hclosedball x hxU
  let g := fun (v : E) => ε • v + x
  have hg_inj : Function.Injective g := by simp [Function.Injective, g, hε.ne']
  have h_g_eq : g '' closedBall 0 1 = closedBall x ε := by
    rw [← Set.image_image (fun v ↦ v + x) (fun v ↦ ε • v) (closedBall 0 1), Set.image_smul,
      smul_unitClosedBall]
    simp only [Real.norm_eq_abs, Set.image_add_right, preimage_add_right_closedBall,
      sub_neg_eq_add, zero_add]
    rw [abs_of_pos hε]
  let e := f ∘ g
  have he_cont : ContinuousOn e (closedBall 0 1):=
    ContinuousOn.image_comp_continuous (h_g_eq ▸ hf_cont.mono hclosedball) (by fun_prop)
  have he_inj : Set.InjOn e (closedBall 0 1) := by
    rw [Set.InjOn.comp_iff hg_inj.injOn, h_g_eq]
    exact Set.InjOn.mono hclosedball hf_inj
  have h_interior : e 0 ∈ interior (e '' closedBall 0 1) :=
    invariance_of_domain_interior e he_cont he_inj
  refine ⟨interior (f '' U), ⟨interior_subset, isOpen_interior, ?_⟩⟩
  unfold e g at h_interior
  rw [Set.image_comp, h_g_eq] at h_interior
  simp only [Function.comp_apply, smul_zero, zero_add] at h_interior
  grw [hfx, hclosedball] at h_interior
  exact h_interior
theorem invariance_of_domain_partial_equiv {x : E} {s : Set E} {f : PartialEquiv E E}
    (hCont : ContinuousOn f f.source) : s ∈ nhds x → s ⊆ f.source →
    f '' s ∈ nhds (f x) := by
  intro hsin hsubset
  obtain ⟨a, ha1, ha2, ha3⟩ := _root_.mem_nhds_iff.mp hsin
  exact _root_.mem_nhds_iff.mpr ⟨f '' a, Set.image_mono ha1, invariance_of_domain_open_map (↑f) a
  ha2 (ContinuousOn.mono hCont (ha1.trans hsubset)) (Set.InjOn.mono (ha1.trans hsubset)
  (PartialEquiv.injOn f)), Set.mem_image_of_mem (↑f) ha3⟩
open Function ModelWithCorners TopologicalSpace
class HasInvarianceOfDomain (X : Type*) [TopologicalSpace X] : Prop where
  invariance_of_domain {x : X} {s : Set X} {f : PartialEquiv X X}
      (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x)
theorem maps_nhds_to_nhds (X : Type*) [TopologicalSpace X]
    [instID : HasInvarianceOfDomain X] {x : X} {s : Set X} {f : PartialEquiv X X}
    (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x) :=
  instID.invariance_of_domain hCont
instance instHasInvarianceOfDomainOfBrouwerFixedPoint : HasInvarianceOfDomain E where
  invariance_of_domain := invariance_of_domain_partial_equiv
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
omit [ChartedSpace H M] in
variable (I) (M) in
theorem independence_of_interior [HasInvarianceOfDomain E] {x : M}
    {f g : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) (hgSource : x ∈ g.source) :
    I (f x) ∈ interior (range I) → I (g x) ∈ interior (range I) := by
  intro hfInterior
  apply mem_interior_iff_mem_nhds.mp at hfInterior
  apply mem_interior_iff_mem_nhds.mpr
  let f' : PartialEquiv M E := f.toPartialEquiv.trans I.toPartialEquiv
  have hf'symmCont : ContinuousOn f'.symm f'.target := by
    apply ContinuousOn.comp (OpenPartialHomeomorph.continuousOn f.symm) ?_ ?_
    · simp only [PartialEquiv.restr_coe_symm, toPartialEquiv_coe_symm]
      exact continuousOn_symm I
    · simp only [PartialEquiv.symm_source, PartialEquiv.restr_coe_symm,
        toPartialEquiv_coe_symm, OpenPartialHomeomorph.symm_toPartialEquiv]
      simp only [f', PartialEquiv.trans_target, target_eq, toPartialEquiv_coe_symm]
      exact fun _ hy ↦ mem_preimage.mp <| mem_of_mem_inter_right hy
  let U₀ : Set M := f.source ∩ g.source
  have hU₀nhds : U₀ ∈ nhds x := by
    apply IsOpen.mem_nhds (IsOpen.inter f.open_source g.open_source) ⟨hfSource, hgSource⟩
  let U : Set E := (f') '' U₀
  have hUf'target : U ⊆ f'.target := by
    rw [← f'.image_source_eq_target]
    apply image_mono
    simpa only [f', PartialEquiv.trans_source, source_eq, preimage_univ, inter_univ] using
      (inter_subset_left : U₀ ⊆ f.source)
  have hf'MapsToU : MapsTo f'.symm U U₀ := by
    intro _ ⟨_, _, hzy⟩
    subst hzy
    simp_all [f', U₀]
  let g' : PartialEquiv M E := g.toPartialEquiv.trans I.toPartialEquiv
  have hg'Cont : ContinuousOn g' U₀ := by
    apply ContinuousOn.mono ?_ <| show U₀ ⊆ g.source by exact inter_subset_right
    apply ContinuousOn.comp ?_ g.continuousOn g.mapsTo
    apply ContinuousOn.mono ?_ (fun _ _ ↦ trivial)
    exact continuousOn_univ.mpr <| I.continuous
  let φ : PartialEquiv E E := f'.symm.trans g'
  have hφCont : ContinuousOn φ U := by
    simp only [PartialEquiv.coe_trans, φ]
    apply ContinuousOn.comp (g := g') hg'Cont ?_ hf'MapsToU
    exact ContinuousOn.mono hf'symmCont hUf'target
  rw [← show φ (I (f x)) = I (g x)
      by simp [φ, f', g', OpenPartialHomeomorph.left_inv f hfSource]]
  have hUφsource : U ⊆ φ.source := by
    rw [PartialEquiv.trans_source]
    simp only [PartialEquiv.symm_source, subset_inter_iff]
    simp_all only [PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      toPartialEquiv_coe_symm, PartialEquiv.trans_target, target_eq, Filter.inter_mem_iff,
      PartialEquiv.coe_trans, toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe, comp_apply,
      subset_inter_iff, image_subset_iff, mapsTo_inter, mapsTo_image_iff, and_self,
      PartialEquiv.trans_source, source_eq, preimage_univ, inter_univ, true_and, f', U₀, U, g', φ]
    exact hf'MapsToU.2
  have hUNhds : U ∈ nhds (I (f x)) := by
    apply nhds_of_nhdsWithin_of_nhds hfInterior
    rw [show U = I '' (f '' U₀) by rw [← image_comp I f U₀]; rfl]
    apply image_mem_nhdsWithin I
    exact OpenPartialHomeomorph.image_mem_nhds f hfSource hU₀nhds
  let φ' : PartialEquiv E E := φ.restr U
  have hφCont'U : ContinuousOn φ' U := by
    simpa only [φ', PartialEquiv.restr_coe] using hφCont
  have hφ'Cont : ContinuousOn φ' φ'.source := by
    rw [PartialEquiv.restr_source φ U]
    exact ContinuousOn.mono hφCont'U inter_subset_right
  have : U ⊆ φ'.source := by
    rw [PartialEquiv.restr_source]
    exact subset_inter hUφsource fun _ a ↦ a
  obtain hMapsNhds := maps_nhds_to_nhds E hφ'Cont hUNhds this
  have : (φ') '' U ⊆ range I := by
    rintro _ ⟨z, _, hzy⟩
    rw [← hzy]
    exact mem_range_self (g (f'.symm z))
  exact Filter.mem_of_superset hMapsNhds this
variable (I) in
theorem isInteriorPoint_iff_any_chart {x : M} [HasInvarianceOfDomain E]
    {f : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) :
    I.IsInteriorPoint x ↔ I (f x) ∈ interior (range I) := by
  constructor <;> intro hx
  · apply isInteriorPoint_iff.mp at hx
    exact (independence_of_interior I M (ChartedSpace.mem_chart_source x) hfSource)
          (by exact (interior_mono <| extChartAt_target_subset_range x) hx)
  · apply isInteriorPoint_iff.mpr
    apply (chartAt H x).mem_interior_extend_target
          ((chartAt H x).map_source <| ChartedSpace.mem_chart_source x)
    exact independence_of_interior I M hfSource (ChartedSpace.mem_chart_source x) hx
variable (I) in
theorem isBoundaryPoint_iff_any_chart {x : M} [HasInvarianceOfDomain E]
    {f : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) :
    (I.IsBoundaryPoint x ↔ I (f x) ∈ frontier (range I)) := by
  apply not_iff_not.mp
  apply Iff.trans <| Iff.symm <| I.isInteriorPoint_iff_not_isBoundaryPoint x
  obtain hInt := isInteriorPoint_iff_any_chart I hfSource
  rw [← self_sdiff_frontier] at hInt
  constructor <;> intro hx
  · exact notMem_of_mem_sdiff <| hInt.mp hx
  · exact hInt.mpr <| mem_sdiff_of_mem (mem_range_self (f x)) hx
theorem isOpen_range_of_isOpen_of_continuous_injective
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    {U : Set E} (hU : IsOpen U) (f : U → M)
    (hfcont : Continuous f) (hfinj : Function.Injective f) :
    IsOpen (Set.range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨u, rfl⟩
  let c : PartialEquiv M E := extChartAt I (f u)
  let f₀ : E → M :=
    Function.extend ((↑) : U → E) f (fun _ ↦ f u)
  have hf₀_eq (x : U) : f₀ x.1 = f x := by
    exact Function.Injective.extend_apply Subtype.val_injective f
      (fun _ ↦ f u) x
  have hf₀_cont : ContinuousOn f₀ U := by
    rw [continuousOn_iff_continuous_restrict]
    convert hfcont using 1
    funext x
    exact hf₀_eq x
  let W : Set E := U ∩ f₀ ⁻¹' c.source
  have hWopen : IsOpen W :=
    hf₀_cont.isOpen_inter_preimage hU (isOpen_extChartAt_source (I := I) (f u))
  have huW : u.1 ∈ W := by
    refine ⟨u.2, ?_⟩
    change f₀ u.1 ∈ c.source
    rw [hf₀_eq u]
    exact mem_extChartAt_source (I := I) (f u)
  let g : E → E := fun x ↦ c (f₀ x)
  have hg_cont : ContinuousOn g W := by
    apply (continuousOn_extChartAt (I := I) (f u)).comp
      (hf₀_cont.mono inter_subset_left)
    exact fun x hx ↦ hx.2
  have hg_inj : Set.InjOn g W := by
    intro x hx y hy hxy
    have hf₀xy : f₀ x = f₀ y :=
      c.injOn hx.2 hy.2 hxy
    have hfx :
        f (⟨x, hx.1⟩ : U) = f (⟨y, hy.1⟩ : U) := by
      rw [← hf₀_eq ⟨x, hx.1⟩, ← hf₀_eq ⟨y, hy.1⟩]
      exact hf₀xy
    exact congrArg Subtype.val (hfinj hfx)
  let φ : PartialEquiv E E :=
    hg_inj.toPartialEquiv g W
  have hφ_cont : ContinuousOn φ φ.source := by
    change ContinuousOn g W
    exact hg_cont
  have hWnhds : W ∈ nhds u.1 :=
    hWopen.mem_nhds huW
  have himage :
      g '' W ∈ nhds (g u.1) := by
    have h :=
      maps_nhds_to_nhds E hφ_cont hWnhds
        (show W ⊆ φ.source by
          change W ⊆ W
          exact subset_rfl)
    change g '' W ∈ nhds (g u.1) at h
    exact h
  obtain ⟨O, hOsub, hOopen, hguO⟩ :=
    _root_.mem_nhds_iff.mp himage
  let Z : Set M := c.source ∩ c ⁻¹' O
  have hZopen : IsOpen Z :=
    (continuousOn_extChartAt (I := I) (f u)).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) (f u)) hOopen
  have hfuZ : f u ∈ Z := by
    refine ⟨mem_extChartAt_source (I := I) (f u), ?_⟩
    change c (f u) ∈ O
    rw [← hf₀_eq u]
    exact hguO
  have hZrange : Z ⊆ Set.range f := by
    intro y hy
    have hcyO : c y ∈ O := hy.2
    obtain ⟨x, hxW, hxcoord⟩ := hOsub hcyO
    have hcy :
        c y = c (f₀ x) := by
      exact hxcoord.symm
    have hyf₀ : y = f₀ x :=
      c.injOn hy.1 hxW.2 hcy
    refine ⟨⟨x, hxW.1⟩, ?_⟩
    rw [← hf₀_eq ⟨x, hxW.1⟩]
    exact hyf₀.symm
  exact Filter.mem_of_superset (hZopen.mem_nhds hfuZ) hZrange
end LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain
end

/- ClassificationOfSurfaces.Moise.Brouwer -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open scoped InnerProductSpace
noncomputable def fixedPointRayScale (p x : Plane) : ℝ :=
  let d := x - p
  let a := ⟪d, d⟫_ℝ
  let b := ⟪p, d⟫_ℝ
  (-b + Real.sqrt (b ^ 2 + a * (1 - ⟪p, p⟫_ℝ))) / a
private lemma fixedPointRayScale_mul_inner (p x : Plane) (hpx : p ≠ x) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x =
      -⟪p, x - p⟫_ℝ + Real.sqrt
        (⟪p, x - p⟫_ℝ ^ 2 + ⟪x - p, x - p⟫_ℝ * (1 - ⟪p, p⟫_ℝ)) := by
  rw [fixedPointRayScale]
  have hdenom : ⟪x - p, x - p⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.mpr (sub_ne_zero.mpr hpx.symm)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hdenom]
private lemma quadratic_root (a b c : ℝ) (ha : 0 < a) (hc : c ≤ 1) :
    a * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) ^ 2 +
        2 * b * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) + c = 1 := by
  let D := b ^ 2 + a * (1 - c)
  let t := (-b + Real.sqrt D) / a
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have ht : a * t = -b + Real.sqrt D := by
    dsimp [t]
    field_simp [ha.ne']
  have hsqrt : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  change a * t ^ 2 + 2 * b * t + c = 1
  have htb : a * t + b = Real.sqrt D := by
    linarith
  calc
    a * t ^ 2 + 2 * b * t + c = ((a * t + b) ^ 2 - b ^ 2) / a + c := by
      field_simp [ha.ne']
      ring
    _ = (D - b ^ 2) / a + c := by rw [htb, hsqrt]
    _ = 1 := by
      dsimp [D]
      field_simp [ha.ne']
      ring
private lemma fixedPointRayScale_quadratic (p x : Plane) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x ^ 2 +
        2 * ⟪p, x - p⟫_ℝ * fixedPointRayScale p x + ⟪p, p⟫_ℝ = 1 := by
  have ha : 0 < ⟪x - p, x - p⟫_ℝ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr hpx.symm)
  have hc : ⟪p, p⟫_ℝ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg p]
  simpa [fixedPointRayScale] using quadratic_root
    ⟪x - p, x - p⟫_ℝ ⟪p, x - p⟫_ℝ ⟪p, p⟫_ℝ ha hc
private lemma fixedPointRayEndpoint_mem_sphere (p x : Plane) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    p + fixedPointRayScale p x • (x - p) ∈ Metric.sphere (0 : Plane) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hquad := fixedPointRayScale_quadratic p x hpx hp
  have hsq : ‖p + fixedPointRayScale p x • (x - p)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm p (x - p)]
    nlinarith [hquad]
  nlinarith [norm_nonneg (p + fixedPointRayScale p x • (x - p))]
private lemma fixedPointRayScale_eq_one_of_mem_sphere (p x : Plane) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) (hx : ‖x‖ = 1) :
    fixedPointRayScale p x = 1 := by
  let a := ⟪x - p, x - p⟫_ℝ
  let b := ⟪p, x - p⟫_ℝ
  let c := ⟪p, p⟫_ℝ
  let t := fixedPointRayScale p x
  have hroot : a * t ^ 2 + 2 * b * t + c = 1 := by
    simpa [a, b, c, t] using fixedPointRayScale_quadratic p x hpx hp
  have hxinner : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]
    norm_num
  have hrootOne : a + 2 * b + c = 1 := by
    rw [show x = p + (x - p) by abel] at hxinner
    simp only [inner_add_left, inner_add_right] at hxinner
    rw [real_inner_comm p (x - p)] at hxinner
    dsimp only [a, b, c]
    nlinarith [hxinner]
  let s : EuclideanGeometry.Sphere Plane := ⟨0, 1⟩
  have hxmem : x ∈ s := by
    change dist x (0 : Plane) = 1
    simpa [dist_zero_right] using hx
  have hple : dist p s.center ≤ s.radius := by
    simpa [s, dist_zero_right] using hp
  have hgeom : 0 < ⟪x - p, x⟫_ℝ := by
    simpa [s] using
      (EuclideanGeometry.inner_pos_or_eq_of_dist_le_radius hxmem hple).resolve_right hpx.symm
  have hab : 0 < a + b := by
    have hinner : ⟪x - p, x⟫_ℝ = a + b := by
      calc
        ⟪x - p, x⟫_ℝ = ⟪x - p, (x - p) + p⟫_ℝ := by
          congr 1
          abel
        _ = a + b := by
          rw [inner_add_right, real_inner_comm p (x - p)]
    rwa [hinner] at hgeom
  have ht : a * t = -b + Real.sqrt (b ^ 2 + a * (1 - c)) := by
    simpa [a, b, c, t] using fixedPointRayScale_mul_inner p x hpx
  have hfactor : 0 < a * (t + 1) + 2 * b := by
    nlinarith [Real.sqrt_nonneg (b ^ 2 + a * (1 - c))]
  have hprod : (t - 1) * (a * (t + 1) + 2 * b) = 0 := by
    nlinarith [hroot, hrootOne]
  have htOne : t = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact False.elim (hfactor.ne' h)
  exact htOne
private lemma continuous_fixedPointRayScale
    (f : Metric.closedBall (0 : Plane) 1 → Metric.closedBall (0 : Plane) 1)
    (hf : Continuous f) (hne : ∀ x, f x ≠ x) :
    Continuous fun x ↦ fixedPointRayScale (f x).1 x.1 := by
  have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
  have hxv : Continuous fun x : Metric.closedBall (0 : Plane) 1 ↦ x.1 :=
    continuous_subtype_val
  have hd : Continuous fun x ↦ x.1 - (f x).1 := hxv.sub hfv
  have ha : Continuous fun x ↦ ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ := hd.inner hd
  have hb : Continuous fun x ↦ ⟪(f x).1, x.1 - (f x).1⟫_ℝ := hfv.inner hd
  have hc : Continuous fun x ↦ ⟪(f x).1, (f x).1⟫_ℝ := hfv.inner hfv
  have hdisc : Continuous fun x ↦
      ⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ * (1 - ⟪(f x).1, (f x).1⟫_ℝ) :=
    hb.pow 2 |>.add (ha.mul (continuous_const.sub hc))
  have hdenom : ∀ x, ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ ≠ 0 := by
    intro x
    apply inner_self_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro h
    apply hne x
    exact Subtype.ext h.symm
  change Continuous fun x ↦
    (-⟪(f x).1, x.1 - (f x).1⟫_ℝ +
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ))) /
      ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ
  have hsqrt : Continuous fun x ↦
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ)) := by
    exact Real.continuous_sqrt.comp hdisc
  exact (hb.neg.add hsqrt).div ha hdenom
theorem brouwer_fixed_point_planeClosedUnitBall
    (f : Metric.closedBall (0 : Plane) 1 → Metric.closedBall (0 : Plane) 1)
    (hf : Continuous f) :
    ∃ x, f x = x := by
  by_contra hfixed
  have hne : ∀ x, f x ≠ x := by
    intro x hx
    exact hfixed ⟨x, hx⟩
  let r : Metric.closedBall (0 : Plane) 1 → Metric.sphere (0 : Plane) 1 := fun x ↦
    ⟨(f x).1 + fixedPointRayScale (f x).1 x.1 • (x.1 - (f x).1), by
      apply fixedPointRayEndpoint_mem_sphere
      · intro heq
        apply hne x
        exact Subtype.ext heq
      · have hp := (f x).2
        rw [Metric.mem_closedBall, dist_zero_right] at hp
        exact hp⟩
  apply no_retraction_planeClosedUnitBall
  refine ⟨r, ?_, ?_⟩
  · apply Continuous.subtype_mk
    have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
    have hxv : Continuous fun x : Metric.closedBall (0 : Plane) 1 ↦ x.1 :=
      continuous_subtype_val
    exact hfv.add ((continuous_fixedPointRayScale f hf hne).smul (hxv.sub hfv))
  · intro z
    apply Subtype.ext
    let x : Metric.closedBall (0 : Plane) 1 :=
      ⟨z.1, Metric.mem_closedBall.mpr z.2.le⟩
    have hpx : (f x).1 ≠ z.1 := by
      intro heq
      apply hne x
      exact Subtype.ext heq
    have hp : ‖(f x).1‖ ≤ 1 := by
      have hp := (f x).2
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      exact hp
    have hz : ‖z.1‖ = 1 := by
      exact mem_sphere_zero_iff_norm.mp z.2
    have hscale := fixedPointRayScale_eq_one_of_mem_sphere (f x).1 z.1 hpx hp hz
    change (f x).1 + fixedPointRayScale (f x).1 z.1 • (z.1 - (f x).1) = z.1
    rw [hscale, one_smul]
    abel
instance :
    LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain.BrouwerFixedPoint Plane where
  brouwer_fixed_point := brouwer_fixed_point_planeClosedUnitBall
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Surface -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
class ChartBoundaryInvariant (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] where
  chartAt_extend_mem_frontier_target_of_boundary :
    ∀ (x : S) {y : S},
      y ∈ (chartAt (EuclideanHalfSpace 2) x).source →
      y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S →
      (chartAt (EuclideanHalfSpace 2) x).extend (modelWithCornersEuclideanHalfSpace 2) y ∈
        frontier
          (((chartAt (EuclideanHalfSpace 2) x).extend
            (modelWithCornersEuclideanHalfSpace 2)).target)
section EvalHypotheses
variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
end EvalHypotheses
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.BoundaryInvariant -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open InvarianceOfDomain Set
instance chartBoundaryInvariant_of_invarianceOfDomain
    (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    ChartBoundaryInvariant S where
  chartAt_extend_mem_frontier_target_of_boundary := by
    intro x y hySource hyBoundary
    let I := modelWithCornersEuclideanHalfSpace 2
    let f := chartAt (EuclideanHalfSpace 2) x
    change f.extend I y ∈ frontier (f.extend I).target
    have hyFrontierRange : f.extend I y ∈ frontier (Set.range I) := by
      exact (isBoundaryPoint_iff_any_chart I (f := f) hySource).mp hyBoundary
    have hyTarget : f.extend I y ∈ (f.extend I).target := by
      apply (f.extend I).map_source
      rwa [f.extend_source]
    apply (mem_frontier_iff_notMem_interior hyTarget).2
    intro hyInterior
    have hyNotInteriorRange : f.extend I y ∉ interior (Set.range I) :=
      (mem_frontier_iff_notMem_interior (Set.mem_range_self (f y))).1 hyFrontierRange
    exact hyNotInteriorRange (f.interior_extend_target_subset_interior_range hyInterior)
def reflectAcrossHalfPlaneBoundary (p : Moise.Plane) : Moise.Plane :=
  WithLp.toLp 2 (fun i => if i = 0 then -p i else p i)
def foldPlaneToHalfSpace (p : Moise.Plane) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 (fun i => if i = 0 then |p i| else p i), by simp⟩
theorem continuous_foldPlaneToHalfSpace :
    Continuous foldPlaneToHalfSpace := by
  unfold foldPlaneToHalfSpace
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] <;>
    fun_prop
theorem norm_foldPlaneToHalfSpace (p : Moise.Plane) :
    ‖(foldPlaneToHalfSpace p).1‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> simp [foldPlaneToHalfSpace]
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.ChartExtraction -/
section
open scoped Manifold
open Topology
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open InvarianceOfDomain
def HalfPlaneSet : Set Plane :=
  {v : Plane | 0 ≤ v 0}
theorem continuous_coordZero : Continuous fun v : Plane => v 0 :=
  PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) (0 : Fin 2)
theorem isOpen_posCoord : IsOpen {v : Plane | 0 < v 0} :=
  isOpen_lt continuous_const continuous_coordZero
section Recenter
noncomputable def recenter (p : Plane) (ε : ℝ) (hε : ε ≠ 0) : Plane ≃ₜ Plane :=
  (Homeomorph.addRight (-p)).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε))
variable {p : Plane} {ε : ℝ}
theorem recenter_apply (hε : ε ≠ 0) (v : Plane) :
    recenter p ε hε v = ε⁻¹ • (v + -p) := rfl
theorem recenter_dist (hε : 0 < ε) (v : Plane) :
    dist (recenter p ε hε.ne' v) 0 = ε⁻¹ * dist v p := by
  rw [recenter_apply, dist_eq_norm, dist_eq_norm, sub_zero, ← sub_eq_add_neg, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hε]
theorem recenter_mem_ball_iff (hε : 0 < ε) {v : Plane} :
    recenter p ε hε.ne' v ∈ Metric.ball 0 1 ↔ v ∈ Metric.ball p ε := by
  rw [Metric.mem_ball, Metric.mem_ball, recenter_dist hε, inv_mul_lt_iff₀ hε, mul_one]
theorem recenter_mem_closedBall_iff (hε : 0 < ε) {v : Plane} :
    recenter p ε hε.ne' v ∈ Metric.closedBall 0 (1 / 2) ↔
      v ∈ Metric.closedBall p (ε / 2) := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, recenter_dist hε,
    inv_mul_le_iff₀ hε]
  constructor <;> intro h <;> linarith
theorem recenter_coordZero (hε : ε ≠ 0) (v : Plane) :
    recenter p ε hε v 0 = ε⁻¹ * (v 0 - p 0) := by
  rw [recenter_apply, sub_eq_add_neg]
  simp
  ring
theorem recenter_mem_halfPlane_iff (hε : 0 < ε) (hp : p 0 = 0) {v : Plane} :
    recenter p ε hε.ne' v ∈ HalfPlaneSet ↔ v ∈ HalfPlaneSet := by
  simp only [HalfPlaneSet, Set.mem_setOf_eq, recenter_coordZero, hp, sub_zero]
  constructor
  · intro h
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [inv_pos.mpr hε]
  · intro h
    positivity
end Recenter
section HalfSpacePlumbing
theorem coordZero_eq_zero_of_mem_frontier {V : Set Plane} (hV : IsOpen V)
    {z : Plane} (hzmem : z ∈ V ∩ HalfPlaneSet) (hz : z ∈ frontier (V ∩ HalfPlaneSet)) :
    z 0 = 0 := by
  by_contra hne
  have hz0 : (0 : ℝ) ≤ z 0 := hzmem.2
  have hpos : 0 < z 0 := lt_of_le_of_ne hz0 (Ne.symm hne)
  have hopen : IsOpen (V ∩ {v : Plane | 0 < v 0}) := hV.inter isOpen_posCoord
  have hsub : V ∩ {v : Plane | 0 < v 0} ⊆ V ∩ HalfPlaneSet := by
    rintro v ⟨hv, hv0⟩
    exact ⟨hv, show (0 : ℝ) ≤ v 0 from le_of_lt hv0⟩
  have hzint : z ∈ interior (V ∩ HalfPlaneSet) :=
    interior_mono hsub (hopen.subset_interior_iff.mpr subset_rfl ⟨hzmem.1, hpos⟩)
  exact (hz.2 hzint).elim
end HalfSpacePlumbing
inductive ChartKind where
  | disk
  | halfDisk
deriving DecidableEq, Repr
def ChartKind.modelRegion : ChartKind → Set Plane
  | .disk => Metric.ball 0 1
  | .halfDisk => {x ∈ Metric.ball 0 1 | 0 ≤ x 0}
def ChartKind.modelCore : ChartKind → Set Plane
  | .disk => Metric.closedBall 0 (1 / 2)
  | .halfDisk => {x ∈ Metric.closedBall 0 (1 / 2) | 0 ≤ x 0}
structure MoiseChart (S : Type*) [TopologicalSpace S] where
  kind : ChartKind
  domain : Set S
  isOpen_domain : IsOpen domain
  chart : domain ≃ₜ kind.modelRegion
namespace MoiseChart
variable {S : Type*} [TopologicalSpace S] (c : MoiseChart S)
def core : Set S :=
  Subtype.val '' (c.chart ⁻¹' {p : c.kind.modelRegion | (p : Plane) ∈ c.kind.modelCore})
theorem core_subset_domain : c.core ⊆ c.domain := by
  rintro x ⟨p, -, rfl⟩
  exact p.2
theorem mem_core_iff {s : S} :
    s ∈ c.core ↔ ∃ hs : s ∈ c.domain, ((c.chart ⟨s, hs⟩ : Plane) ∈ c.kind.modelCore) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, by simpa using hy⟩
  · rintro ⟨hs, h⟩
    exact ⟨⟨s, hs⟩, h, rfl⟩
end MoiseChart
section Extraction
open scoped Manifold
variable (S : Type*) [TopologicalSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
def MoiseChart.BoundaryFaithful {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (c : MoiseChart S) : Prop :=
  (c.kind = ChartKind.disk →
    ∀ y ∈ c.domain, y ∉ (modelWithCornersEuclideanHalfSpace 2).boundary S) ∧
  (c.kind = ChartKind.halfDisk →
    ∀ y (hy : y ∈ c.domain),
      y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S ↔
        ((c.chart ⟨y, hy⟩ : Plane) 0 = 0))
theorem chartImage_eq_inter (x : S) :
    Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target =
      ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
          (chartAt (EuclideanHalfSpace 2) x).target) ∩ HalfPlaneSet := by
  have h1 := (chartAt (EuclideanHalfSpace 2) x).extend_target
    (I := modelWithCornersEuclideanHalfSpace 2)
  have h2 := (chartAt (EuclideanHalfSpace 2) x).extend_target'
    (I := modelWithCornersEuclideanHalfSpace 2)
  have hval : (modelWithCornersEuclideanHalfSpace 2) ''
      (chartAt (EuclideanHalfSpace 2) x).target =
        Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target := rfl
  have hrange : Set.range (modelWithCornersEuclideanHalfSpace 2) = HalfPlaneSet :=
    range_modelWithCornersEuclideanHalfSpace 2
  rw [← hval, ← h2, h1, hrange]
theorem chartImage_mem_nhds_of_coord_pos (x : S)
    (hpt : (0 : ℝ) <
      (((chartAt (EuclideanHalfSpace 2) x) x)).1 0) :
    Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target ∈
      𝓝 ((((chartAt (EuclideanHalfSpace 2) x) x)).1) := by
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  have hptE : (((chartAt (EuclideanHalfSpace 2) x) x)).1 ∈
      Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target :=
    ⟨_, (chartAt (EuclideanHalfSpace 2) x).map_source hxsource, rfl⟩
  rw [chartImage_eq_inter] at hptE ⊢
  have hVopen : IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
      (chartAt (EuclideanHalfSpace 2) x).target) :=
    (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
      (modelWithCornersEuclideanHalfSpace 2).continuous_symm
  have hH : HalfPlaneSet ∈
      𝓝 ((((chartAt (EuclideanHalfSpace 2) x) x)).1) :=
    Filter.mem_of_superset (isOpen_posCoord.mem_nhds hpt) fun v hv =>
      show (0 : ℝ) ≤ v 0 from le_of_lt hv
  exact Filter.inter_mem (hVopen.mem_nhds hptE.1) hH
theorem chartImage_mem_nhdsWithin (x : S) :
    Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target ∈
      𝓝[HalfPlaneSet] (((chartAt (EuclideanHalfSpace 2) x) x).1) := by
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  have hptE : (((chartAt (EuclideanHalfSpace 2) x) x)).1 ∈
      Subtype.val '' (chartAt (EuclideanHalfSpace 2) x).target :=
    ⟨_, (chartAt (EuclideanHalfSpace 2) x).map_source hxsource, rfl⟩
  rw [chartImage_eq_inter] at hptE ⊢
  have hVopen : IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
      (chartAt (EuclideanHalfSpace 2) x).target) :=
    (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
      (modelWithCornersEuclideanHalfSpace 2).continuous_symm
  exact mem_nhdsWithin.mpr ⟨_, hVopen, hptE.1, subset_rfl⟩
theorem coordZero_of_boundary (x : S) {y : S}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hybd : y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S) :
    (((chartAt (EuclideanHalfSpace 2) x) y)).1 0 = 0 := by
  have hcbi := ChartBoundaryInvariant.chartAt_extend_mem_frontier_target_of_boundary
    (S := S) x hy hybd
  have hmem : ((chartAt (EuclideanHalfSpace 2) x).extend
      (modelWithCornersEuclideanHalfSpace 2)) y ∈
        ((chartAt (EuclideanHalfSpace 2) x).extend
          (modelWithCornersEuclideanHalfSpace 2)).target := by
    apply PartialEquiv.map_source
    rw [(chartAt (EuclideanHalfSpace 2) x).extend_source
      (I := modelWithCornersEuclideanHalfSpace 2)]
    exact hy
  have htarget_eq : ((chartAt (EuclideanHalfSpace 2) x).extend
      (modelWithCornersEuclideanHalfSpace 2)).target =
        ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
          (chartAt (EuclideanHalfSpace 2) x).target) ∩ HalfPlaneSet := by
    rw [(chartAt (EuclideanHalfSpace 2) x).extend_target
      (I := modelWithCornersEuclideanHalfSpace 2),
      range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hVopen : IsOpen ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
      (chartAt (EuclideanHalfSpace 2) x).target) :=
    (chartAt (EuclideanHalfSpace 2) x).open_target.preimage
      (modelWithCornersEuclideanHalfSpace 2).continuous_symm
  rw [htarget_eq] at hmem hcbi
  exact coordZero_eq_zero_of_mem_frontier hVopen hmem hcbi
theorem exists_moiseChart_of_coord_pos (x : S)
    (hpt : (0 : ℝ) <
      (((chartAt (EuclideanHalfSpace 2) x) x)).1 0) :
    ∃ c : MoiseChart S, c.BoundaryFaithful ∧ c.core ∈ 𝓝 x := by
  classical
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (chartImage_mem_nhds_of_coord_pos S x hpt)
      (isOpen_posCoord.mem_nhds hpt))
  set pt : Plane := (((chartAt (EuclideanHalfSpace 2) x) x)).1
    with hptdef
  set domain : Set S := (chartAt (EuclideanHalfSpace 2) x).source ∩
      (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt ε) with hdomdef
  have hdomOpen : IsOpen domain :=
    (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hdom_sub : domain ⊆ (chartAt (EuclideanHalfSpace 2) x).source := Set.inter_subset_left
  set f : domain → Plane := fun y =>
    recenter pt ε hε.ne'
      (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 with hfdef
  have hf_emb : Topology.IsEmbedding f := by
    have hcomp := ((recenter pt ε hε.ne').isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp
        (Topology.IsEmbedding.subtypeVal.comp
          ((chartAt (EuclideanHalfSpace 2) x).toHomeomorphSourceTarget.isEmbedding.comp
            (Topology.IsEmbedding.inclusion hdom_sub)))))
    convert hcomp using 1
    funext y
    simp [hfdef, Function.comp]
  have hrange : Set.range f = Metric.ball 0 1 := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      exact (recenter_mem_ball_iff hε).mpr y.2.2
    · intro hw
      have hv : recenter pt ε hε.ne' ((recenter pt ε hε.ne').symm w) ∈ Metric.ball 0 1 := by
        rw [Homeomorph.apply_symm_apply]
        exact hw
      have hvball : (recenter pt ε hε.ne').symm w ∈ Metric.ball pt ε :=
        (recenter_mem_ball_iff hε).mp hv
      obtain ⟨⟨u, hu_target, hu_val⟩, -⟩ := hball hvball
      have hy0source : (chartAt (EuclideanHalfSpace 2) x).symm u ∈
          (chartAt (EuclideanHalfSpace 2) x).source :=
        (chartAt (EuclideanHalfSpace 2) x).map_target hu_target
      have hy0img : (chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) = u :=
        (chartAt (EuclideanHalfSpace 2) x).right_inv hu_target
      have hy0dom : (chartAt (EuclideanHalfSpace 2) x).symm u ∈ domain := by
        refine ⟨hy0source, ?_⟩
        change ((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) : EuclideanHalfSpace 2) ∈
            Subtype.val ⁻¹' Metric.ball pt ε
        rw [hy0img]
        change u.1 ∈ Metric.ball pt ε
        rw [hu_val]
        exact hvball
      refine ⟨⟨_, hy0dom⟩, ?_⟩
      change recenter pt ε hε.ne'
        (((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u))).1 = w
      rw [hy0img, hu_val]
      exact (recenter pt ε hε.ne').apply_symm_apply w
  refine ⟨⟨ChartKind.disk, domain, hdomOpen,
    hf_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    intro _ y hydom hybd
    have h0 := coordZero_of_boundary S x (hdom_sub hydom) hybd
    obtain ⟨-, hpos⟩ := hball hydom.2
    exact absurd h0 (ne_of_gt hpos)
  ·
    intro hk
    simp at hk
  ·
    have hNopen : IsOpen ((chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2))) :=
      (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
        (Metric.isOpen_ball.preimage continuous_subtype_val)
    have hxN : x ∈ (chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2)) := by
      refine ⟨hxsource, ?_⟩
      change pt ∈ Metric.ball pt (ε / 2)
      exact Metric.mem_ball_self (by positivity)
    refine Filter.mem_of_superset (hNopen.mem_nhds hxN) ?_
    intro s hs
    rw [MoiseChart.mem_core_iff]
    have hsdom : s ∈ domain :=
      ⟨hs.1, Metric.ball_subset_ball (by linarith) hs.2⟩
    refine ⟨hsdom, ?_⟩
    change f ⟨s, hsdom⟩ ∈ ChartKind.disk.modelCore
    exact (recenter_mem_closedBall_iff hε).mpr (Metric.ball_subset_closedBall hs.2)
theorem exists_moiseChart_of_coord_zero (x : S)
    (hpt : (((chartAt (EuclideanHalfSpace 2) x) x)).1 0 = 0) :
    ∃ c : MoiseChart S, c.BoundaryFaithful ∧ c.core ∈ 𝓝 x := by
  classical
  have hxsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    mem_chart_source (EuclideanHalfSpace 2) x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (chartImage_mem_nhdsWithin S x)
  set pt : Plane := (((chartAt (EuclideanHalfSpace 2) x) x)).1
    with hptdef
  set domain : Set S := (chartAt (EuclideanHalfSpace 2) x).source ∩
      (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt ε) with hdomdef
  have hdomOpen : IsOpen domain :=
    (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hdom_sub : domain ⊆ (chartAt (EuclideanHalfSpace 2) x).source := Set.inter_subset_left
  set f : domain → Plane := fun y =>
    recenter pt ε hε.ne'
      (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 with hfdef
  have hf_emb : Topology.IsEmbedding f := by
    have hcomp := ((recenter pt ε hε.ne').isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp
        (Topology.IsEmbedding.subtypeVal.comp
          ((chartAt (EuclideanHalfSpace 2) x).toHomeomorphSourceTarget.isEmbedding.comp
            (Topology.IsEmbedding.inclusion hdom_sub)))))
    convert hcomp using 1
    funext y
    simp [hfdef, Function.comp]
  have hrange : Set.range f = ChartKind.halfDisk.modelRegion := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(recenter_mem_ball_iff hε).mpr y.2.2, ?_⟩
      have hyH : (((chartAt (EuclideanHalfSpace 2) x) y.1)).1 ∈
          HalfPlaneSet :=
        ((chartAt (EuclideanHalfSpace 2) x) y.1).2
      exact (recenter_mem_halfPlane_iff hε hpt).mpr hyH
    · rintro ⟨hw1, hw0⟩
      have hv : recenter pt ε hε.ne' ((recenter pt ε hε.ne').symm w) = w :=
        (recenter pt ε hε.ne').apply_symm_apply w
      have hvball : (recenter pt ε hε.ne').symm w ∈ Metric.ball pt ε := by
        apply (recenter_mem_ball_iff hε).mp
        rw [hv]
        exact hw1
      have hvH : (recenter pt ε hε.ne').symm w ∈ HalfPlaneSet := by
        apply (recenter_mem_halfPlane_iff hε hpt).mp
        rw [hv]
        exact hw0
      obtain ⟨u, hu_target, hu_val⟩ := hball ⟨hvball, hvH⟩
      have hy0source : (chartAt (EuclideanHalfSpace 2) x).symm u ∈
          (chartAt (EuclideanHalfSpace 2) x).source :=
        (chartAt (EuclideanHalfSpace 2) x).map_target hu_target
      have hy0img : (chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) = u :=
        (chartAt (EuclideanHalfSpace 2) x).right_inv hu_target
      have hy0dom : (chartAt (EuclideanHalfSpace 2) x).symm u ∈ domain := by
        refine ⟨hy0source, ?_⟩
        change ((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u) : EuclideanHalfSpace 2) ∈
            Subtype.val ⁻¹' Metric.ball pt ε
        rw [hy0img]
        change u.1 ∈ Metric.ball pt ε
        rw [hu_val]
        exact hvball
      refine ⟨⟨_, hy0dom⟩, ?_⟩
      change recenter pt ε hε.ne'
        (((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm u))).1 = w
      rw [hy0img, hu_val]
      exact (recenter pt ε hε.ne').apply_symm_apply w
  refine ⟨⟨ChartKind.halfDisk, domain, hdomOpen,
    hf_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    intro hk
    simp at hk
  ·
    intro _ y hydom
    constructor
    · intro hybd
      have h0 := coordZero_of_boundary S x (hdom_sub hydom) hybd
      change (f ⟨y, hydom⟩) 0 = 0
      rw [hfdef]
      simp only [recenter_coordZero, hpt, sub_zero]
      rw [h0]
      ring
    · intro hline
      have h0 :
          (((chartAt (EuclideanHalfSpace 2) x) y)).1 0 = 0 := by
        change (f ⟨y, hydom⟩) 0 = 0 at hline
        rw [hfdef] at hline
        simp only [recenter_coordZero, hpt, sub_zero] at hline
        exact (mul_eq_zero.mp hline).resolve_left (inv_ne_zero hε.ne')
      apply
        (isBoundaryPoint_iff_any_chart
          (M := S) (modelWithCornersEuclideanHalfSpace 2)
          (f := chartAt (EuclideanHalfSpace 2) x)
          (hdom_sub hydom)).mpr
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      exact h0.symm
  ·
    have hNopen : IsOpen ((chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2))) :=
      (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage
        (Metric.isOpen_ball.preimage continuous_subtype_val)
    have hxN : x ∈ (chartAt (EuclideanHalfSpace 2) x).source ∩
        (chartAt (EuclideanHalfSpace 2) x) ⁻¹' (Subtype.val ⁻¹' Metric.ball pt (ε / 2)) := by
      refine ⟨hxsource, ?_⟩
      change pt ∈ Metric.ball pt (ε / 2)
      exact Metric.mem_ball_self (by positivity)
    refine Filter.mem_of_superset (hNopen.mem_nhds hxN) ?_
    intro s hs
    rw [MoiseChart.mem_core_iff]
    have hsdom : s ∈ domain :=
      ⟨hs.1, Metric.ball_subset_ball (by linarith) hs.2⟩
    refine ⟨hsdom, ?_⟩
    change f ⟨s, hsdom⟩ ∈ ChartKind.halfDisk.modelCore
    refine ⟨(recenter_mem_closedBall_iff hε).mpr (Metric.ball_subset_closedBall hs.2), ?_⟩
    have hsH : (((chartAt (EuclideanHalfSpace 2) x) s)).1 ∈
        HalfPlaneSet :=
      ((chartAt (EuclideanHalfSpace 2) x) s).2
    exact (recenter_mem_halfPlane_iff hε hpt).mpr hsH
theorem exists_moiseChart_core_mem_nhds (x : S) :
    ∃ c : MoiseChart S, c.BoundaryFaithful ∧ c.core ∈ 𝓝 x := by
  rcases lt_or_eq_of_le
      (((chartAt (EuclideanHalfSpace 2) x) x : EuclideanHalfSpace 2)).2 with h | h
  · exact exists_moiseChart_of_coord_pos S x h
  · exact exists_moiseChart_of_coord_zero S x h.symm
end Extraction
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.IntrinsicComplex -/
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
abbrev restrictFaces (p : Finset K.Vertex → Prop) [DecidablePred p] : IntrinsicTwoComplex where
  Vertex := K.Vertex
  faces := K.faces.filter p
  faces_card := by
    intro t ht
    exact K.faces_card t (Finset.mem_filter.mp ht).1
def restrictFacesInclusion (p : Finset K.Vertex → Prop) [DecidablePred p] :
    (K.restrictFaces p).realization → K.realization :=
  fun x => ⟨x.1, x.2.1, by
    rcases x.2.2 with ⟨t, ht, hxt⟩
    exact ⟨t, (Finset.mem_filter.mp ht).1, hxt⟩⟩
@[simp] theorem restrictFacesInclusion_val (p : Finset K.Vertex → Prop) [DecidablePred p]
    (x : (K.restrictFaces p).realization) :
    (K.restrictFacesInclusion p x).1 = x.1 := rfl
theorem isEmbedding_restrictFacesInclusion (p : Finset K.Vertex → Prop) [DecidablePred p] :
    _root_.Topology.IsEmbedding (K.restrictFacesInclusion p) := by
  constructor
  · apply _root_.Topology.IsInducing.of_comp
      (Continuous.subtype_mk continuous_subtype_val _)
      continuous_subtype_val
    have hsub : _root_.Topology.IsInducing
        ((↑) : (K.restrictFaces p).realization → ((K.restrictFaces p).Vertex → ℝ)) :=
      _root_.Topology.IsEmbedding.subtypeVal.isInducing
    simpa only [Function.comp_def, restrictFacesInclusion_val] using hsub
  · intro x y hxy
    exact Subtype.ext (congrArg (fun z : K.realization => z.1) hxy)
def edges : Finset (Finset K.Vertex) :=
  K.faces.biUnion fun t => t.powersetCard 2
theorem card_of_mem_edges {e : Finset K.Vertex} (he : e ∈ K.edges) : e.card = 2 := by
  rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
  exact (Finset.mem_powersetCard.mp het).2
abbrev Edge : Type := {e : Finset K.Vertex // e ∈ K.edges}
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
namespace Subdivision
end Subdivision
namespace IsPLMap
end IsPLMap
namespace PLHomeomorph
end PLHomeomorph
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.IntrinsicMidpointSubdivision -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
@[simp] theorem zmod3_add_two_add_one (i : ZMod 3) : i + 2 + 1 = i :=
  (by decide : ∀ i : ZMod 3, i + 2 + 1 = i) i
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
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.PolygonalJordan -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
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
noncomputable def planeComplexEquiv : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm
theorem norm_planeComplexEquiv (x : Plane) : ‖planeComplexEquiv x‖ = ‖x‖ :=
  planeComplexEquiv.norm_map x
variable (J : PolygonalCircle)
end PolygonalCircle
namespace PolygonalCircle
variable (J : PolygonalCircle)
end PolygonalCircle
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.CommonSubdivision -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace TriangleMesh
variable (M : TriangleMesh)
end TriangleMesh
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
namespace PlaneComplex
variable (K : PlaneComplex)
end PlaneComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.IntrinsicSubdivision -/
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
end PlaneComplex
namespace IntrinsicTwoComplex
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.Anchors -/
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

/- ClassificationOfSurfaces.Moise.IntrinsicFaceModel -/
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
noncomputable def faceVertexEmbedding (t : K.Face) : Fin 3 ↪ K.Vertex where
  toFun i := (K.faceVertexEquiv t i).1
  inj' := fun _ _ hij => (K.faceVertexEquiv t).injective (Subtype.ext hij)
theorem faceVertexEmbedding_cyclic (t : K.Face) (i : ZMod 3) :
    K.faceVertexEmbedding t ((ZMod.finEquiv 3).symm i) = K.faceVertex t i := rfl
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
        rw [← Finset.sum_coe_sort]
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
noncomputable def facePlaneHomeomorph (t : K.Face) :
    K.ClosedFace t ≃ₜ standardTrianglePlaneComplex.support :=
  (K.faceReindexHomeomorph t).trans
    (standardTrianglePlaneComplex.realizationHomeomorph
      standardTrianglePlaneComplex_pure)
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
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.IntrinsicCellwiseExtension -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable {K : IntrinsicTwoComplex} {h : K.realization → Plane}
  {hcont : Continuous h} {hinj : Function.Injective h}
namespace FacePLFilling
end FacePLFilling
noncomputable def containingFace (x : K.realization) : K.Face :=
  ⟨Classical.choose x.2.2, (Classical.choose_spec x.2.2).1⟩
theorem mem_faceCarrier_containingFace (x : K.realization) :
    x ∈ K.faceCarrier (K.containingFace x).1 :=
  (Classical.choose_spec x.2.2).2
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.LocallyFiniteTriangulation -/
section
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
end Moise
namespace TriangleFamily
variable {A B : Type*} [DecidableEq A] [DecidableEq B]
end TriangleFamily
namespace Moise
namespace LocallyFiniteTriangleComplex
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
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.AdaptiveOpenComplex -/
section
open scoped BigOperators
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex) (U : Set K.realization)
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
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.EmbeddedComplexValence -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open InvarianceOfDomain
private theorem max_pos_add_max_neg_eq_abs (x : ℝ) :
    max x 0 + max (-x) 0 = |x| := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero,
      abs_of_nonneg hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_add,
      abs_of_nonpos hx']
private theorem max_pos_sub_max_neg_eq_self (x : ℝ) :
    max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_sub,
      neg_neg]
section
variable {S : Type*} [TopologicalSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
private theorem exists_pair_pages_open_neighborhood
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (ι : GeometricRealization V F → S)
    (hι : _root_.Topology.IsEmbedding ι) (t u : Finset V) (htF : t ∈ F) (huF : u ∈ F)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (htc : t = insert c {a, b}) (hud : u = insert d {a, b}) :
    ∃ edgeMid : GeometricRealization V F, ∃ W : Set S,
      W ∈ nhds (ι edgeMid) ∧
        edgeMid.1 = (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 ∧
        ∀ y : GeometricRealization V F, ι y ∈ W → ∀ k : V,
          k ≠ a → k ≠ b → k ≠ c → k ≠ d → y.1 k = 0 := by
  let O : Set Plane := {x | |x 0| < 1 / 4 ∧ |x 1| < 1 / 4}
  have hOopen : IsOpen O := by
    have h0 : Continuous (fun x : Plane ↦ |x 0|) := by fun_prop
    have h1 : Continuous (fun x : Plane ↦ |x 1|) := by fun_prop
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)
  let weight (x : Plane) : V → ℝ :=
    (1 / 2 - x 0) • Pi.single a 1 +
      (1 / 2 + x 0 - |x 1|) • Pi.single b 1 +
      max (x 1) 0 • Pi.single c 1 + max (-x 1) 0 • Pi.single d 1
  have weight_a (x : Plane) : weight x a = 1 / 2 - x 0 := by
    simp [weight, hab, hac, had]
  have weight_b (x : Plane) : weight x b = 1 / 2 + x 0 - |x 1| := by
    simp [weight, hab, hbc, hbd]
  have weight_c (x : Plane) : weight x c = max (x 1) 0 := by
    simp [weight, hac, hbc, hcd]
  have weight_d (x : Plane) : weight x d = max (-x 1) 0 := by
    simp [weight, had, hbd, hcd]
  have weight_other (x : Plane) {z : V}
      (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d) : weight x z = 0 := by
    simp [weight, hza, hzb, hzc, hzd]
  have sum_pi_single (q : V) : ∑ z, Pi.single q (1 : ℝ) z = 1 := by
    rw [Fintype.sum_eq_single q]
    · simp
    · intro z hz
      exact Pi.single_eq_of_ne hz 1
  have weight_nonneg (x : O) (z : V) : 0 ≤ weight x.1 z := by
    by_cases hza : z = a
    · subst z
      rw [weight_a]
      linarith [(abs_lt.mp x.2.1).2]
    by_cases hzb : z = b
    · subst z
      rw [weight_b]
      linarith [(abs_lt.mp x.2.1).1, x.2.2]
    by_cases hzc : z = c
    · subst z
      rw [weight_c]
      exact le_max_right _ _
    by_cases hzd : z = d
    · subst z
      rw [weight_d]
      exact le_max_right _ _
    rw [weight_other _ hza hzb hzc hzd]
  have weight_sum (x : Plane) : ∑ z, weight x z = 1 := by
    simp_rw [weight, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      sum_pi_single a, sum_pi_single b, sum_pi_single c, sum_pi_single d]
    simp only [smul_eq_mul, mul_one]
    linarith [max_pos_add_max_neg_eq_abs (x 1)]
  have weight_supported (x : O) : ∃ s ∈ F, ∀ z ∉ s, weight x.1 z = 0 := by
    by_cases hx : 0 ≤ x.1 1
    · refine ⟨t, htF, ?_⟩
      intro z hzt
      have hza : z ≠ a := fun h ↦ hzt (h ▸ by simp [htc])
      have hzb : z ≠ b := fun h ↦ hzt (h ▸ by simp [htc])
      have hzc : z ≠ c := fun h ↦ hzt (h ▸ by simp [htc])
      by_cases hzd : z = d
      · subst z
        rw [weight_d, max_eq_right (neg_nonpos.mpr hx)]
      · exact weight_other _ hza hzb hzc hzd
    · have hx' : x.1 1 ≤ 0 := le_of_not_ge hx
      refine ⟨u, huF, ?_⟩
      intro z hzu
      have hza : z ≠ a := fun h ↦ hzu (h ▸ by simp [hud])
      have hzb : z ≠ b := fun h ↦ hzu (h ▸ by simp [hud])
      have hzd : z ≠ d := fun h ↦ hzu (h ▸ by simp [hud])
      by_cases hzc : z = c
      · subst z
        rw [weight_c, max_eq_right hx']
      · exact weight_other _ hza hzb hzc hzd
  let fan : O → GeometricRealization V F := fun x ↦
    ⟨weight x.1, ⟨weight_nonneg x, weight_sum x.1⟩, weight_supported x⟩
  have fan_continuous : Continuous fan := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro z
    change Continuous fun x : O ↦ weight x.1 z
    simp only [weight, Pi.add_apply, Pi.smul_apply]
    fun_prop
  have fan_injective : Function.Injective fan := by
    intro x y hxy
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hval : weight x.1 = weight y.1 := congrArg Subtype.val hxy
    fin_cases i
    · change x.1 (0 : Fin 2) = y.1 (0 : Fin 2)
      have ha := congrFun hval a
      rw [weight_a, weight_a] at ha
      linarith
    · change x.1 (1 : Fin 2) = y.1 (1 : Fin 2)
      have hc := congrFun hval c
      have hd := congrFun hval d
      rw [weight_c, weight_c] at hc
      rw [weight_d, weight_d] at hd
      linarith [max_pos_sub_max_neg_eq_self (x.1 1),
        max_pos_sub_max_neg_eq_self (y.1 1)]
  let pairMap : O → S := fun x ↦ ι (fan x)
  have pairOpen : IsOpen (Set.range pairMap) :=
    isOpen_range_of_isOpen_of_continuous_injective
      (modelWithCornersEuclideanHalfSpace 2) hOopen pairMap
        (hι.continuous.comp fan_continuous) (hι.injective.comp fan_injective)
  let zeroO : O := ⟨0, by simp [O]⟩
  have midpoint_weight : weight zeroO.1 =
      (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 := by
    funext z
    by_cases hza : z = a
    · subst z
      simp [weight, zeroO, hab, had]
    by_cases hzb : z = b
    · subst z
      simp [weight, zeroO, hab, hbd]
    simp [weight, zeroO, hza, hzb]
  let edgeMid : GeometricRealization V F := fan zeroO
  refine ⟨edgeMid, Set.range pairMap, pairOpen.mem_nhds ⟨zeroO, rfl⟩, ?_, ?_⟩
  · exact midpoint_weight
  · intro y hy k hka hkb hkc hkd
    obtain ⟨x, hx⟩ := hy
    have hsource : fan x = y := hι.injective hx
    have hk := congrFun (congrArg Subtype.val hsource) k
    change weight x.1 k = y.1 k at hk
    rw [weight_other _ hka hkb hkc hkd] at hk
    exact hk.symm
theorem edge_valence_le_two_of_isEmbedding
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V))
    (hcard : ∀ t ∈ F, t.card = 3)
    (ι : GeometricRealization V F → S)
    (hι : _root_.Topology.IsEmbedding ι)
    (e : Finset V) (hecard : e.card = 2) :
    (F.filter fun t ↦ e ⊆ t).card ≤ 2 := by
  classical
  by_contra hnot
  have hthree : 2 < (F.filter fun t ↦ e ⊆ t).card := by omega
  obtain ⟨t, u, v, ht, hu, hv, htu, htv, huv⟩ :=
    Finset.two_lt_card_iff.mp hthree
  have htF : t ∈ F := (Finset.mem_filter.mp ht).1
  have huF : u ∈ F := (Finset.mem_filter.mp hu).1
  have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
  have het : e ⊆ t := (Finset.mem_filter.mp ht).2
  have heu : e ⊆ u := (Finset.mem_filter.mp hu).2
  have hev : e ⊆ v := (Finset.mem_filter.mp hv).2
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hecard
  have extra_vertex
      (s : Finset V) (hsF : s ∈ F) (hes : e ⊆ s) :
      ∃ c : V, c ∉ e ∧ s = insert c e := by
    have hdiffcard : (s \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hes, hcard s hsF, hecard]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiffcard
    refine ⟨c, ?_, ?_⟩
    · have hcMem : c ∈ s \ e := by rw [hc]; simp
      exact (Finset.mem_sdiff.mp hcMem).2
    · symm
      rw [← Finset.sdiff_union_of_subset hes, hc]
      simp
  obtain ⟨c, hce, htc⟩ := extra_vertex t htF het
  obtain ⟨d, hde, hud⟩ := extra_vertex u huF heu
  obtain ⟨k, hke, hvk⟩ := extra_vertex v hvF hev
  have hac : a ≠ c := by
    intro h
    apply hce
    rw [← h]
    simp [he]
  have hbc : b ≠ c := by
    intro h
    apply hce
    rw [← h]
    simp [he]
  have had : a ≠ d := by
    intro h
    apply hde
    rw [← h]
    simp [he]
  have hbd : b ≠ d := by
    intro h
    apply hde
    rw [← h]
    simp [he]
  have hak : a ≠ k := by
    intro h
    apply hke
    rw [← h]
    simp [he]
  have hbk : b ≠ k := by
    intro h
    apply hke
    rw [← h]
    simp [he]
  have hcd : c ≠ d := by
    intro h
    apply htu
    rw [htc, hud, h]
  have hck : c ≠ k := by
    intro h
    apply htv
    rw [htc, hvk, h]
  have hdk : d ≠ k := by
    intro h
    apply huv
    rw [hud, hvk, h]
  have sum_pi_single (q : V) :
      ∑ z, Pi.single q (1 : ℝ) z = 1 := by
    rw [Fintype.sum_eq_single q]
    · simp
    · intro z hz
      exact Pi.single_eq_of_ne hz 1
  obtain ⟨edgeMid, W, hedgeOpen, midpoint_weight, hWsupport⟩ :=
    exists_pair_pages_open_neighborhood F ι hι t u htF huF a b c d hab hac hbc had hbd
      hcd (by simpa [he] using htc) (by simpa [he] using hud)
  let thirdWeight (r : Set.Icc (0 : ℝ) 1) : V → ℝ :=
    ((1 - r.1) / 2) • Pi.single a 1 +
      ((1 - r.1) / 2) • Pi.single b 1 +
      r.1 • Pi.single k 1
  have third_nonneg (r : Set.Icc (0 : ℝ) 1) (z : V) :
      0 ≤ thirdWeight r z := by
    have hcoef : 0 ≤ (1 - r.1) / 2 := by
      exact div_nonneg (sub_nonneg.mpr r.2.2) (by norm_num)
    by_cases hza : z = a
    · subst z
      simpa [thirdWeight, hab, hak] using hcoef
    by_cases hzb : z = b
    · subst z
      simpa [thirdWeight, hab, hbk] using hcoef
    by_cases hzk : z = k
    · subst z
      simpa [thirdWeight, hak, hbk] using r.2.1
    simp [thirdWeight, hza, hzb, hzk]
  have third_sum (r : Set.Icc (0 : ℝ) 1) :
      ∑ z, thirdWeight r z = 1 := by
    simp_rw [thirdWeight, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    rw [sum_pi_single a, sum_pi_single b, sum_pi_single k]
    ring
  have third_supported (r : Set.Icc (0 : ℝ) 1) :
      ∃ s ∈ F, ∀ z ∉ s, thirdWeight r z = 0 := by
    refine ⟨v, hvF, ?_⟩
    intro z hzv
    have hza : z ≠ a := fun h ↦ hzv (h ▸ hev (by simp [he]))
    have hzb : z ≠ b := fun h ↦ hzv (h ▸ hev (by simp [he]))
    have hzk : z ≠ k := fun h ↦ hzv (h ▸ by
      rw [hvk]
      exact Finset.mem_insert_self _ _)
    simp [thirdWeight, hza, hzb, hzk]
  let third : Set.Icc (0 : ℝ) 1 → GeometricRealization V F :=
    fun r ↦
      ⟨thirdWeight r, ⟨third_nonneg r, third_sum r⟩,
        third_supported r⟩
  have third_continuous : Continuous third := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro z
    change Continuous fun r : Set.Icc (0 : ℝ) 1 ↦ thirdWeight r z
    simp only [thirdWeight, Pi.add_apply, Pi.smul_apply]
    fun_prop
  let zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have third_zero : third zeroIcc = edgeMid := by
    apply Subtype.ext
    change thirdWeight zeroIcc = edgeMid.1
    rw [midpoint_weight]
    funext z
    simp [thirdWeight, zeroIcc]
  have hpre :
      (ι ∘ third) ⁻¹' W ∈ nhds zeroIcc := by
    have hcont : Continuous (ι ∘ third) :=
      hι.continuous.comp third_continuous
    apply hcont.continuousAt
    change W ∈ nhds (ι (third zeroIcc))
    rw [third_zero]
    exact hedgeOpen
  obtain ⟨G, hGsub, hGopen, hzeroG⟩ :=
    _root_.mem_nhds_iff.mp hpre
  obtain ⟨ε, hεpos, hεball⟩ :=
    Metric.isOpen_iff.mp hGopen zeroIcc hzeroG
  let r₀ : ℝ := min (ε / 2) (1 / 2)
  have hr₀pos : 0 < r₀ := lt_min (half_pos hεpos) (by norm_num)
  have hr₀one : r₀ ≤ 1 := by
    exact (min_le_right _ _).trans (by norm_num)
  let r : Set.Icc (0 : ℝ) 1 := ⟨r₀, le_of_lt hr₀pos, hr₀one⟩
  have hrzero : r ≠ zeroIcc := by
    intro h
    have : r₀ = 0 := congrArg Subtype.val h
    linarith
  have hrG : r ∈ G := by
    apply hεball
    change dist r zeroIcc < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r₀ - 0| < ε
    rw [sub_zero, abs_of_pos hr₀pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hεpos)
  have hrPair : ι (third r) ∈ W :=
    hGsub hrG
  have hkThird : thirdWeight r k = r₀ := by
    simp [thirdWeight, r, hak, hbk]
  have hkZero := hWsupport (third r) hrPair k
    (Ne.symm hak) (Ne.symm hbk) (Ne.symm hck) (Ne.symm hdk)
  change thirdWeight r k = 0 at hkZero
  rw [hkThird] at hkZero
  linarith
end
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.IntrinsicMarkedFan -/
section
open scoped BigOperators
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
namespace EdgeMarking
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
theorem faceCenter_ne_vertexPoint (t : K.Face) (v : K.UsedVertex) :
    K.faceCenter t ≠ K.vertexPoint v := by
  intro h
  have hcoord := congrArg (fun x : K.realization ↦ x.1 v.1) h
  by_cases hvt : v.1 ∈ t.1
  · rw [K.faceCenter_coordinate t hvt] at hcoord
    norm_num [vertexPoint] at hcoord
  · have hzero : (K.faceCenter t).1 v.1 = 0 :=
      K.faceCenter_mem_faceCarrier t v.1 hvt
    rw [hzero] at hcoord
    norm_num [vertexPoint] at hcoord
namespace EdgeMarking
end EdgeMarking
namespace EdgeMarking
end EdgeMarking
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.ChartInductionCore -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
open InvarianceOfDomain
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
def support : Set S :=
  Set.range T.embed
theorem isCompact_support : IsCompact T.support :=
  isCompact_range T.isEmbedding.continuous
abbrev restrictFaces (p : Finset T.Vertex → Prop) [DecidablePred p] : PartialTriangulation S where
  Vertex := T.Vertex
  faces := T.faces.filter p
  faces_card := by
    intro t ht
    exact T.faces_card t (Finset.mem_filter.mp ht).1
  embed := T.embed ∘ T.toIntrinsic.restrictFacesInclusion p
  isEmbedding := T.isEmbedding.comp (T.toIntrinsic.isEmbedding_restrictFacesInclusion p)
theorem restrictFaces_support (p : Finset T.Vertex → Prop) [DecidablePred p] :
    (T.restrictFaces p).support =
      T.embed '' {x : T.toIntrinsic.realization |
        ∃ t ∈ T.faces, p t ∧ x ∈ T.toIntrinsic.faceCarrier t} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    let x : T.toIntrinsic.realization := T.toIntrinsic.restrictFacesInclusion p z
    refine ⟨x, ?_, rfl⟩
    rcases z.2.2 with ⟨t, ht, hzt⟩
    exact ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2, hzt⟩
  · rintro ⟨x, ⟨t, ht, hpt, hxt⟩, rfl⟩
    let z : (T.toIntrinsic.restrictFaces p).realization :=
      ⟨x.1, x.2.1, ⟨t, Finset.mem_filter.mpr ⟨ht, hpt⟩, hxt⟩⟩
    exact ⟨z, rfl⟩
end PartialTriangulation
namespace LocallyFiniteTriangleComplex
end LocallyFiniteTriangleComplex
namespace MoiseChart
variable {S : Type*} [TopologicalSpace S] (c : MoiseChart S)
end MoiseChart
namespace ChartKind
end ChartKind
namespace PartialTriangulation
variable {S : Type*} [TopologicalSpace S]
namespace PolygonalReplacementPresentation
variable {X : Type*} [TopologicalSpace X] {V : Set Plane}
end PolygonalReplacementPresentation
namespace PolygonalReplacementSourceAtlas
end PolygonalReplacementSourceAtlas
namespace PolygonalReplacementPresentation
variable {X : Type*} [TopologicalSpace X] {V : Set Plane}
end PolygonalReplacementPresentation
namespace SynchronizedPatch
variable {ι : Type*} [Fintype ι]
end SynchronizedPatch
namespace SynchronizedTarget
variable {ι : Type*} [Fintype ι]
end SynchronizedTarget
namespace RelativeSynchronizedTarget
variable {ι : Type*} [Fintype ι]
end RelativeSynchronizedTarget
open LocallyFiniteTriangleComplex PolygonalReplacementSourceAtlas RelativeSynchronizedTarget
namespace PolygonalReplacementSourceAtlas
end PolygonalReplacementSourceAtlas
end PartialTriangulation
open PartialTriangulation.RelativeSynchronizedTarget
section EvalHypotheses
variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
omit [T2Space S] [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
omit [T2Space S] [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
omit [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
omit [ConnectedSpace S]
  [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] in
open PartialTriangulation.PolygonalReplacementSourceAtlas
end EvalHypotheses
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.PuncturedSurface -/
section
open Set Topology
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise
def foldDiskToHalfDisk :
    ChartKind.disk.modelRegion → ChartKind.halfDisk.modelRegion :=
  fun p => ⟨(foldPlaneToHalfSpace p).1, by
    constructor
    · have hp : (p : Plane) ∈ Metric.ball 0 1 := by
        exact p.2
      simpa only [Metric.mem_ball, dist_zero_right, norm_foldPlaneToHalfSpace] using hp
    · exact (foldPlaneToHalfSpace p).2⟩
theorem continuous_foldDiskToHalfDisk : Continuous foldDiskToHalfDisk := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp
    (continuous_foldPlaneToHalfSpace.comp continuous_subtype_val)
theorem finite_preimage_foldDiskToHalfDisk
    (s : Set ChartKind.halfDisk.modelRegion) (hs : s.Finite) :
    (foldDiskToHalfDisk ⁻¹' s).Finite := by
  apply hs.preimage'
  intro q hq
  let candidates : Set Plane := {q.1, reflectAcrossHalfPlaneBoundary q.1}
  have hcandidates : candidates.Finite := by
    exact (Set.finite_singleton _).insert _
  have hpreCandidates :
      ((Subtype.val : ChartKind.disk.modelRegion → Plane) ⁻¹' candidates).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn hcandidates
  apply hpreCandidates.subset
  intro p hp
  change foldDiskToHalfDisk p = q at hp
  have hval : (foldPlaneToHalfSpace (p : Plane)).1 = (q : Plane) :=
    congrArg Subtype.val hp
  have h0 : |(p : Plane) 0| = (q : Plane) 0 := by
    simpa [foldPlaneToHalfSpace] using congrArg (fun z : Plane => z 0) hval
  have h1 : (p : Plane) 1 = (q : Plane) 1 := by
    simpa [foldPlaneToHalfSpace] using congrArg (fun z : Plane => z 1) hval
  have hq0 : 0 ≤ (q : Plane) 0 := q.2.2
  rcases (abs_eq hq0).mp h0 with hpos | hneg
  · change (p : Plane) ∈ candidates
    exact Set.mem_insert_iff.mpr (Or.inl (plane_ext hpos h1))
  · change (p : Plane) ∈ candidates
    apply Set.mem_insert_iff.mpr
    right
    apply Set.mem_singleton_iff.mpr
    apply plane_ext
    · simpa [reflectAcrossHalfPlaneBoundary] using hneg
    · simpa [reflectAcrossHalfPlaneBoundary] using h1
theorem surjective_foldDiskToHalfDisk :
    Function.Surjective foldDiskToHalfDisk := by
  intro q
  let p : ChartKind.disk.modelRegion := ⟨q.1, by
    simpa [ChartKind.modelRegion] using q.2.1⟩
  refine ⟨p, Subtype.ext ?_⟩
  apply plane_ext
  · simp [foldDiskToHalfDisk, foldPlaneToHalfSpace, abs_of_nonneg q.2.2, p]
  · simp [foldDiskToHalfDisk, foldPlaneToHalfSpace, p]
theorem diskModel_compl_finite_isPathConnected
    (s : Set ChartKind.disk.modelRegion) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  let e : Plane ≃ₜ ChartKind.disk.modelRegion := Homeomorph.unitBall
  rw [← e.isPathConnected_preimage]
  rw [preimage_compl]
  apply Set.Countable.isPathConnected_compl_of_one_lt_rank
  · apply Module.one_lt_rank_of_one_lt_finrank
    simp [Plane]
  · exact (Set.Finite.preimage e.injective.injOn hs).countable
theorem halfDiskModel_compl_finite_isPathConnected
    (s : Set ChartKind.halfDisk.modelRegion) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  have hpre : (foldDiskToHalfDisk ⁻¹' s).Finite :=
    finite_preimage_foldDiskToHalfDisk s hs
  have hpath :
      IsPathConnected ((foldDiskToHalfDisk ⁻¹' s)ᶜ) :=
    diskModel_compl_finite_isPathConnected _ hpre
  have himage := hpath.image continuous_foldDiskToHalfDisk
  rw [← preimage_compl,
    Set.image_preimage_eq _ surjective_foldDiskToHalfDisk] at himage
  exact himage
theorem ChartKind.isPathConnected_compl_finite
    (k : ChartKind) (s : Set k.modelRegion) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  cases k with
  | disk => exact diskModel_compl_finite_isPathConnected s hs
  | halfDisk => exact halfDiskModel_compl_finite_isPathConnected s hs
namespace MoiseChart
variable {S : Type*} [TopologicalSpace S] (c : MoiseChart S)
theorem isPathConnected_compl_finite_subtype
    (s : Set c.domain) (hs : s.Finite) :
    IsPathConnected sᶜ := by
  let t : Set c.kind.modelRegion := c.chart.symm ⁻¹' s
  have ht : t.Finite :=
    Set.Finite.preimage c.chart.symm.injective.injOn hs
  have hmodel : IsPathConnected tᶜ :=
    c.kind.isPathConnected_compl_finite t ht
  have hpre : IsPathConnected (c.chart ⁻¹' tᶜ) :=
    c.chart.isPathConnected_preimage.mpr hmodel
  have heq : c.chart ⁻¹' t = s := by
    ext x
    simp [t]
  rw [preimage_compl, heq] at hpre
  exact hpre
theorem isPathConnected_domain_diff_finite
    (s : Set S) (hs : s.Finite) :
    IsPathConnected (c.domain \ s) := by
  let t : Set c.domain := (Subtype.val : c.domain → S) ⁻¹' s
  have ht : t.Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn hs
  have hpath : IsPathConnected tᶜ :=
    c.isPathConnected_compl_finite_subtype t ht
  have himage := hpath.image continuous_subtype_val
  convert himage using 1
  ext x
  simp [t]
end MoiseChart
theorem isConnected_compl_finite_of_locally_pathConnected
    {S : Type*} [TopologicalSpace S] [T1Space S] [ConnectedSpace S]
    {F : Set S} (hF : F.Finite)
    (hlocal : ∀ p ∈ F, ∃ U : Set S,
      IsOpen U ∧ p ∈ U ∧ IsPathConnected (U \ F)) :
    IsConnected Fᶜ := by
  classical
  by_cases hFempty : F = ∅
  · simpa [hFempty] using
      (isConnected_univ : IsConnected (Set.univ : Set S))
  have hcomplNonempty : Fᶜ.Nonempty := by
    obtain ⟨p, hpF⟩ := Set.nonempty_iff_ne_empty.mpr hFempty
    obtain ⟨U, _hUopen, _hpU, hpath⟩ := hlocal p hpF
    obtain ⟨x, _hxU, hxF⟩ := hpath.nonempty
    exact ⟨x, hxF⟩
  refine ⟨hcomplNonempty, ?_⟩
  intro u v hu hv hcover hUne hVne
  by_contra hinter
  let A : Set S := Fᶜ ∩ u
  let B : Set S := Fᶜ ∩ v
  have hAopen : IsOpen A := hF.isClosed.isOpen_compl.inter hu
  have hBopen : IsOpen B := hF.isClosed.isOpen_compl.inter hv
  have hABcover : Fᶜ ⊆ A ∪ B := by
    intro x hx
    rcases hcover hx with hxu | hxv
    · exact Or.inl ⟨hx, hxu⟩
    · exact Or.inr ⟨hx, hxv⟩
  have hABdisjoint : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hinter ⟨x, hxA.1, hxA.2, hxB.2⟩
  choose U hUopen hpU hUpath using
    fun p : F ↦ hlocal p.1 p.2
  have hside (p : F) :
      U p \ F ⊆ A ∨ U p \ F ⊆ B := by
    obtain ⟨x, hx⟩ := (hUpath p).nonempty
    rcases hABcover hx.2 with hxA | hxB
    · left
      exact (hUpath p).isConnected.isPreconnected.subset_left_of_subset_union
        hAopen hBopen hABdisjoint
        (fun _ hy ↦ hABcover hy.2) ⟨x, hx, hxA⟩
    · right
      exact (hUpath p).isConnected.isPreconnected.subset_right_of_subset_union
        hAopen hBopen hABdisjoint
        (fun _ hy ↦ hABcover hy.2) ⟨x, hx, hxB⟩
  let Left (p : F) : Prop := U p \ F ⊆ A
  have hright (p : F) (hp : ¬Left p) :
      U p \ F ⊆ B :=
    (hside p).resolve_left hp
  let W (p : F) : Set S := U p \ (F \ {p.1})
  have hWopen (p : F) : IsOpen (W p) := by
    exact (hUopen p).inter (hF.sdiff |>.isClosed.isOpen_compl)
  have hpW (p : F) : p.1 ∈ W p := by
    refine ⟨hpU p, ?_⟩
    rintro ⟨_, hpne⟩
    exact hpne rfl
  have eq_center_of_mem_W_of_mem_F (p : F) {x : S}
      (hxW : x ∈ W p) (hxF : x ∈ F) :
      x = p.1 := by
    by_contra hxp
    apply hxW.2
    exact ⟨hxF, by simpa using hxp⟩
  let L : Set S := {x | ∃ p : F, Left p ∧ x = p.1}
  let R : Set S := {x | ∃ p : F, ¬Left p ∧ x = p.1}
  let A' : Set S := A ∪ L
  let B' : Set S := B ∪ R
  have hA'open : IsOpen A' := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxA | ⟨p, hpLeft, rfl⟩
    · exact ⟨A, Set.subset_union_left, hAopen, hxA⟩
    · refine ⟨W p, ?_, hWopen p, hpW p⟩
      intro y hyW
      by_cases hyF : y ∈ F
      · right
        exact ⟨p, hpLeft, eq_center_of_mem_W_of_mem_F p hyW hyF⟩
      · left
        exact hpLeft ⟨hyW.1, hyF⟩
  have hB'open : IsOpen B' := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxB | ⟨p, hpLeft, rfl⟩
    · exact ⟨B, Set.subset_union_left, hBopen, hxB⟩
    · refine ⟨W p, ?_, hWopen p, hpW p⟩
      intro y hyW
      by_cases hyF : y ∈ F
      · right
        exact ⟨p, hpLeft, eq_center_of_mem_W_of_mem_F p hyW hyF⟩
      · left
        exact hright p hpLeft ⟨hyW.1, hyF⟩
  have hA'B'disjoint : Disjoint A' B' := by
    rw [Set.disjoint_left]
    intro x hxA' hxB'
    rcases hxA' with hxA | ⟨p, hpLeft, hp⟩
    · rcases hxB' with hxB | ⟨q, _hqLeft, hq⟩
      · exact Set.disjoint_left.mp hABdisjoint hxA hxB
      · exact hxA.1 (hq ▸ q.2)
    · rcases hxB' with hxB | ⟨q, hqLeft, hq⟩
      · exact hxB.1 (hp ▸ p.2)
      · apply hqLeft
        have hpq : p = q := by
          apply Subtype.ext
          exact hp.symm.trans hq
        simpa [hpq] using hpLeft
  have hA'B'cover : (Set.univ : Set S) ⊆ A' ∪ B' := by
    intro x _
    by_cases hxF : x ∈ F
    · let p : F := ⟨x, hxF⟩
      by_cases hpLeft : Left p
      · exact Or.inl (Or.inr ⟨p, hpLeft, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, hpLeft, rfl⟩)
    · rcases hABcover hxF with hxA | hxB
      · exact Or.inl (Or.inl hxA)
      · exact Or.inr (Or.inl hxB)
  have hA'ne : ((Set.univ : Set S) ∩ A').Nonempty := by
    obtain ⟨x, hxF, hxu⟩ := hUne
    exact ⟨x, Set.mem_univ x, Or.inl ⟨hxF, hxu⟩⟩
  have hB'ne : ((Set.univ : Set S) ∩ B').Nonempty := by
    obtain ⟨x, hxF, hxv⟩ := hVne
    exact ⟨x, Set.mem_univ x, Or.inl ⟨hxF, hxv⟩⟩
  obtain ⟨x, _, hxA', hxB'⟩ := isPreconnected_univ
    A' B' hA'open hB'open hA'B'cover hA'ne hB'ne
  exact Set.disjoint_left.mp hA'B'disjoint hxA' hxB'
theorem isConnected_compl_finite_surface
    {S : Type*} [TopologicalSpace S] [T1Space S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    {F : Set S} (hF : F.Finite) :
    IsConnected Fᶜ := by
  apply isConnected_compl_finite_of_locally_pathConnected hF
  intro p hpF
  obtain ⟨c, _hfaithful, hcore⟩ :=
    exists_moiseChart_core_mem_nhds S p
  refine ⟨c.domain, c.isOpen_domain, ?_,
    c.isPathConnected_domain_diff_finite F hF⟩
  exact c.core_subset_domain (mem_of_mem_nhds hcore)
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Moise.DualConnectivity -/
section
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace TriangleFamily
variable {Vertex : Type*} [DecidableEq Vertex]
def FaceReachable (faces : Finset (Finset Vertex)) (root : Face faces)
    (t : Finset Vertex) : Prop :=
  ∃ ht : t ∈ faces,
    Relation.ReflTransGen (FaceAdjacent faces) root ⟨t, ht⟩
omit [DecidableEq Vertex] in
theorem faceReachable_iff
    {faces : Finset (Finset Vertex)} (root f : Face faces) :
    FaceReachable faces root f.1 ↔
      Relation.ReflTransGen (FaceAdjacent faces) root f := by
  constructor
  · rintro ⟨hf, hpath⟩
    simpa only [Subtype.coe_eta] using hpath
  · intro hpath
    exact ⟨f.2, hpath⟩
omit [DecidableEq Vertex] in
theorem faceReachable_root
    {faces : Finset (Finset Vertex)} (root : Face faces) :
    FaceReachable faces root root.1 :=
  (faceReachable_iff root root).2 Relation.ReflTransGen.refl
omit [DecidableEq Vertex] in
theorem not_faceAdjacent_of_faceReachable_of_not
    {faces : Finset (Finset Vertex)} (root f g : Face faces)
    (hf : FaceReachable faces root f.1)
    (hg : ¬FaceReachable faces root g.1) :
    ¬FaceAdjacent faces f g := by
  intro hfg
  apply hg
  have hpath : Relation.ReflTransGen (FaceAdjacent faces) root f :=
    (faceReachable_iff root f).1 hf
  have hpath' : Relation.ReflTransGen (FaceAdjacent faces) root g :=
    Relation.ReflTransGen.tail hpath hfg
  exact (faceReachable_iff root g).2 hpath'
end TriangleFamily
namespace Moise
namespace PartialTriangulation
variable {S : Type*} [TopologicalSpace S] (T : PartialTriangulation S)
theorem isDualConnected_of_support_eq_univ
    [T2Space S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    (hcovers : T.support = Set.univ) :
    TriangleFamily.IsDualConnected T.faces := by
  classical
  by_contra hnotDual
  simp only [TriangleFamily.IsDualConnected, not_forall] at hnotDual
  obtain ⟨root, other, hother⟩ := hnotDual
  let Reach : Finset T.Vertex → Prop :=
    TriangleFamily.FaceReachable T.faces root
  let A : Set S := (T.restrictFaces Reach).support
  let B : Set S := (T.restrictFaces fun t ↦ ¬Reach t).support
  let vertices : Set S :=
    Set.range fun v : T.toIntrinsic.UsedVertex ↦
      T.embed (T.toIntrinsic.vertexPoint v)
  have hAclosed : IsClosed A :=
    (T.restrictFaces Reach).isCompact_support.isClosed
  have hBclosed : IsClosed B :=
    (T.restrictFaces fun t ↦ ¬Reach t).isCompact_support.isClosed
  have hverticesFinite : vertices.Finite :=
    Set.finite_range _
  have hABcover : (Set.univ : Set S) ⊆ A ∪ B := by
    intro x _
    have hxSupport : x ∈ T.support := by
      rw [hcovers]
      exact Set.mem_univ x
    obtain ⟨z, rfl⟩ := hxSupport
    rcases z.2.2 with ⟨t, ht, hzt⟩
    by_cases hReach : Reach t
    · left
      change T.embed z ∈ (T.restrictFaces Reach).support
      rw [T.restrictFaces_support]
      exact ⟨z, ⟨t, ht, hReach, hzt⟩, rfl⟩
    · right
      change T.embed z ∈ (T.restrictFaces fun t ↦ ¬Reach t).support
      rw [T.restrictFaces_support]
      exact ⟨z, ⟨t, ht, hReach, hzt⟩, rfl⟩
  have hABinter : A ∩ B ⊆ vertices := by
    rintro x ⟨hxA, hxB⟩
    change x ∈ (T.restrictFaces Reach).support at hxA
    rw [T.restrictFaces_support] at hxA
    change x ∈ (T.restrictFaces fun t ↦ ¬Reach t).support at hxB
    rw [T.restrictFaces_support] at hxB
    rcases hxA with ⟨a, ⟨f, hf, hfReach, haf⟩, hax⟩
    rcases hxB with ⟨b, ⟨g, hg, hgNotReach, hbg⟩, hbx⟩
    have hab : a = b :=
      T.isEmbedding.injective (hax.trans hbx.symm)
    subst b
    let fFace : TriangleFamily.Face T.faces := ⟨f, hf⟩
    let gFace : TriangleFamily.Face T.faces := ⟨g, hg⟩
    have hnotAdjacent :
        ¬TriangleFamily.FaceAdjacent T.faces fFace gFace :=
      TriangleFamily.not_faceAdjacent_of_faceReachable_of_not
        root fFace gFace hfReach hgNotReach
    have hcard : (f ∩ g).card ≤ 1 := by
      simpa [fFace, gFace] using
        TriangleFamily.card_inter_le_one_of_not_faceAdjacent hnotAdjacent
    have haInter :
        a ∈ T.toIntrinsic.faceCarrier (f ∩ g) := by
      rw [← T.toIntrinsic.faceCarrier_inter f g]
      exact ⟨haf, hbg⟩
    obtain ⟨v, hav⟩ :=
      T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
        (⟨f, hf⟩ : T.toIntrinsic.Face)
        Finset.inter_subset_left hcard haInter
    refine ⟨v, ?_⟩
    exact (congrArg T.embed hav.symm).trans hax
  have hotherNotReach : ¬Reach other.1 := by
    intro hReach
    apply hother
    exact (TriangleFamily.faceReachable_iff root other).1 hReach
  let rootCenter : S :=
    T.embed (T.toIntrinsic.faceCenter
      (⟨root.1, root.2⟩ : T.toIntrinsic.Face))
  let otherCenter : S :=
    T.embed (T.toIntrinsic.faceCenter
      (⟨other.1, other.2⟩ : T.toIntrinsic.Face))
  have hrootCenterA : rootCenter ∈ A := by
    change rootCenter ∈ (T.restrictFaces Reach).support
    rw [T.restrictFaces_support]
    refine ⟨T.toIntrinsic.faceCenter
      (⟨root.1, root.2⟩ : T.toIntrinsic.Face), ?_, rfl⟩
    refine ⟨root.1, root.2, ?_,
      T.toIntrinsic.faceCenter_mem_faceCarrier
        (⟨root.1, root.2⟩ : T.toIntrinsic.Face)⟩
    exact TriangleFamily.faceReachable_root root
  have hotherCenterB : otherCenter ∈ B := by
    change otherCenter ∈ (T.restrictFaces fun t ↦ ¬Reach t).support
    rw [T.restrictFaces_support]
    refine ⟨T.toIntrinsic.faceCenter
      (⟨other.1, other.2⟩ : T.toIntrinsic.Face), ?_, rfl⟩
    exact ⟨other.1, other.2, hotherNotReach,
      T.toIntrinsic.faceCenter_mem_faceCarrier
        (⟨other.1, other.2⟩ : T.toIntrinsic.Face)⟩
  have hrootCenterNotVertices : rootCenter ∈ verticesᶜ := by
    rintro ⟨v, hv⟩
    apply T.toIntrinsic.faceCenter_ne_vertexPoint
      (⟨root.1, root.2⟩ : T.toIntrinsic.Face) v
    apply T.isEmbedding.injective
    simpa [rootCenter] using hv.symm
  have hotherCenterNotVertices : otherCenter ∈ verticesᶜ := by
    rintro ⟨v, hv⟩
    apply T.toIntrinsic.faceCenter_ne_vertexPoint
      (⟨other.1, other.2⟩ : T.toIntrinsic.Face) v
    apply T.isEmbedding.injective
    simpa [otherCenter] using hv.symm
  have hrootCenterNotB : rootCenter ∈ Bᶜ := by
    intro hrootB
    exact hrootCenterNotVertices (hABinter ⟨hrootCenterA, hrootB⟩)
  have hotherCenterNotA : otherCenter ∈ Aᶜ := by
    intro hotherA
    exact hotherCenterNotVertices (hABinter ⟨hotherA, hotherCenterB⟩)
  have hcover : verticesᶜ ⊆ Bᶜ ∪ Aᶜ := by
    intro x hxVertices
    by_cases hxA : x ∈ A
    · left
      intro hxB
      exact hxVertices (hABinter ⟨hxA, hxB⟩)
    · exact Or.inr hxA
  have hleftNonempty : (verticesᶜ ∩ Bᶜ).Nonempty :=
    ⟨rootCenter, hrootCenterNotVertices, hrootCenterNotB⟩
  have hrightNonempty : (verticesᶜ ∩ Aᶜ).Nonempty :=
    ⟨otherCenter, hotherCenterNotVertices, hotherCenterNotA⟩
  obtain ⟨x, _hxVertices, hxNotB, hxNotA⟩ :=
    (isConnected_compl_finite_surface hverticesFinite).isPreconnected
      Bᶜ Aᶜ hBclosed.isOpen_compl hAclosed.isOpen_compl
      hcover hleftNonempty hrightNonempty
  rcases hABcover (Set.mem_univ x) with hxA | hxB
  · exact hxNotA hxA
  · exact hxNotB hxB
end PartialTriangulation
end Moise
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
theorem faces_isDualConnected
    [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    TriangleFamily.IsDualConnected T.faces := by
  letI : T2Space S := T.t2Space
  let P : Moise.PartialTriangulation S := {
    Vertex := T.Vertex
    faces := T.faces
    faces_card := T.faces_card
    embed := T.homeo
    isEmbedding := T.homeo.isEmbedding }
  have hsupport : P.support = Set.univ :=
    Set.range_eq_univ.mpr T.homeo.surjective
  exact P.isDualConnected_of_support_eq_univ hsupport
theorem surfaceIncidence
    [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    T.SurfaceIncidence := by
  refine {
    faces_nonempty := T.faces_nonempty
    edge_valence_le_two := ?_
    dual_connected := T.faces_isDualConnected }
  intro e he
  have hecard : e.card = 2 := by
    change e ∈ T.edges at he
    exact T.card_of_mem_edges he
  exact Moise.edge_valence_le_two_of_isEmbedding
    T.faces T.faces_card T.homeo T.homeo.isEmbedding e hecard
end GeometricTriangulation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.Triangulation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
inductive OrientedEdge (α : Type*) where
  | pos : α → OrientedEdge α
  | neg : α → OrientedEdge α
deriving DecidableEq, Repr, Fintype
namespace OrientedEdge
def edge {α : Type*} : OrientedEdge α → α
  | pos e => e
  | neg e => e
def flip {α : Type*} : OrientedEdge α → OrientedEdge α
  | pos e => neg e
  | neg e => pos e
end OrientedEdge
structure FiniteSurfaceTriangulation.Valid
    (Vertex Edge Triangle : Type*) [DecidableEq Vertex]
    (edgeVertices : Edge → Finset Vertex)
    (triangleVertices : Triangle → Finset Vertex)
    (edgeSource edgeTarget : Edge → Vertex)
    (triangleBoundary : Triangle → List (OrientedEdge Edge)) : Prop where
  edge_card : ∀ e : Edge, (edgeVertices e).card = 2
  triangle_card : ∀ t : Triangle, (triangleVertices t).card = 3
  edgeSource_mem : ∀ e : Edge, edgeSource e ∈ edgeVertices e
  edgeTarget_mem : ∀ e : Edge, edgeTarget e ∈ edgeVertices e
  edgeSource_ne_edgeTarget : ∀ e : Edge, edgeSource e ≠ edgeTarget e
  boundary_edge_vertices_subset :
    ∀ t : Triangle, ∀ oe ∈ triangleBoundary t,
      edgeVertices oe.edge ⊆ triangleVertices t
structure FiniteSurfaceTriangulation (S : Type*) [TopologicalSpace S] where
  Vertex : Type
  Edge : Type
  Triangle : Type
  vertexFintype : Fintype Vertex
  vertexDecidableEq : DecidableEq Vertex
  edgeFintype : Fintype Edge
  triangleFintype : Fintype Triangle
  realization : Type
  realizationTop : TopologicalSpace realization
  edgeVertices : Edge → Finset Vertex
  triangleVertices : Triangle → Finset Vertex
  edgeSource : Edge → Vertex
  edgeTarget : Edge → Vertex
  triangleBoundary : Triangle → List (OrientedEdge Edge)
  edgeIsBoundary : Edge → Prop
  isSurfaceTriangulation :
    FiniteSurfaceTriangulation.Valid Vertex Edge Triangle edgeVertices triangleVertices
      edgeSource edgeTarget triangleBoundary
  homeomorphSurface : Nonempty (realization ≃ₜ S)
instance {S : Type*} [TopologicalSpace S] (T : FiniteSurfaceTriangulation S) : TopologicalSpace T.realization := T.realizationTop
instance {S : Type*} [TopologicalSpace S] (T : FiniteSurfaceTriangulation S) : Fintype T.Vertex := T.vertexFintype
instance {S : Type*} [TopologicalSpace S] (T : FiniteSurfaceTriangulation S) : DecidableEq T.Vertex := T.vertexDecidableEq
instance {S : Type*} [TopologicalSpace S] (T : FiniteSurfaceTriangulation S) : Fintype T.Edge := T.edgeFintype
instance {S : Type*} [TopologicalSpace S] (T : FiniteSurfaceTriangulation S) : Fintype T.Triangle := T.triangleFintype
namespace FiniteSurfaceTriangulation
abbrev BoundaryPosition {S : Type*} [TopologicalSpace S]
    (T : FiniteSurfaceTriangulation S) :=
  Σ t : T.Triangle, Fin (T.triangleBoundary t).length
namespace BoundaryPosition
def orientedEdge {S : Type*} [TopologicalSpace S] {T : FiniteSurfaceTriangulation S}
    (o : T.BoundaryPosition) : OrientedEdge T.Edge :=
  (T.triangleBoundary o.1).get o.2
def edge {S : Type*} [TopologicalSpace S] {T : FiniteSurfaceTriangulation S}
    (o : T.BoundaryPosition) : T.Edge :=
  o.orientedEdge.edge
end BoundaryPosition
def TriangleAdjacent {S : Type*} [TopologicalSpace S]
    (T : FiniteSurfaceTriangulation S) (f g : T.Triangle) : Prop :=
  ∃ df ∈ T.triangleBoundary f, ∃ dg ∈ T.triangleBoundary g, df.edge = dg.edge
structure IncidenceCertificate {S : Type*} [TopologicalSpace S]
    (T : FiniteSurfaceTriangulation S) : Prop where
  triangle_nonempty : Nonempty T.Triangle
  boundary_rotated_injective :
    ∀ f g, (T.triangleBoundary f).IsRotated (T.triangleBoundary g) → f = g
  edge_used : ∀ e, ∃ o : T.BoundaryPosition, o.edge = e
  edge_valence_le_two :
    ∀ e (o₀ o₁ o₂ : T.BoundaryPosition),
      o₀.edge = e → o₁.edge = e → o₂.edge = e →
        o₀ = o₁ ∨ o₀ = o₂ ∨ o₁ = o₂
  dual_connected :
    ∀ f g, Relation.ReflTransGen T.TriangleAdjacent f g
end FiniteSurfaceTriangulation
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
abbrev toIntrinsic : Moise.IntrinsicTwoComplex where
  Vertex := T.Vertex
  faces := T.faces
  faces_card := T.faces_card
noncomputable def orientedEdgeSource : OrientedEdge T.Edge → T.Vertex
  | OrientedEdge.pos e => T.edgeSource e
  | OrientedEdge.neg e => T.edgeTarget e
noncomputable def orientedEdgeTarget : OrientedEdge T.Edge → T.Vertex
  | OrientedEdge.pos e => T.edgeTarget e
  | OrientedEdge.neg e => T.edgeSource e
noncomputable def orientedFaceEdge (t : T.Triangle) (i : ZMod 3) :
    OrientedEdge T.Edge :=
  let e := T.toIntrinsic.faceEdge t i
  if T.edgeSource e = T.toIntrinsic.faceVertex t i then
    OrientedEdge.pos e
  else
    OrientedEdge.neg e
@[simp] theorem orientedFaceEdge_edge (t : T.Triangle) (i : ZMod 3) :
    (T.orientedFaceEdge t i).edge = T.toIntrinsic.faceEdge t i := by
  rw [orientedFaceEdge]
  split_ifs <;> rfl
@[simp] theorem orientedFaceEdge_source (t : T.Triangle) (i : ZMod 3) :
    T.orientedEdgeSource (T.orientedFaceEdge t i) =
      T.toIntrinsic.faceVertex t i := by
  rw [orientedFaceEdge]
  split_ifs with h
  · exact h
  · rcases T.toIntrinsic.faceEdge_endpoint_order t i with hforward | hreverse
    · exact (h hforward.1).elim
    · exact hreverse.2
@[simp] theorem orientedFaceEdge_target (t : T.Triangle) (i : ZMod 3) :
    T.orientedEdgeTarget (T.orientedFaceEdge t i) =
      T.toIntrinsic.faceVertex t (i + 1) := by
  rw [orientedFaceEdge]
  split_ifs with h
  · rcases T.toIntrinsic.faceEdge_endpoint_order t i with hforward | hreverse
    · exact hforward.2
    · exact (T.toIntrinsic.faceVertex_ne_next t i
        (h.symm.trans hreverse.1)).elim
  · rcases T.toIntrinsic.faceEdge_endpoint_order t i with hforward | hreverse
    · exact (h hforward.1).elim
    · exact hreverse.1
noncomputable abbrev triangleBoundary (t : T.Triangle) : List (OrientedEdge T.Edge) :=
  List.ofFn fun i : Fin 3 => T.orientedFaceEdge t (ZMod.finEquiv 3 i)
@[simp] theorem triangleBoundary_length (t : T.Triangle) :
    (T.triangleBoundary t).length = 3 := by
  simp [triangleBoundary]
theorem triangleBoundary_get (t : T.Triangle)
    (i : Fin (T.triangleBoundary t).length) :
    (T.triangleBoundary t).get i =
      T.orientedFaceEdge t
        (ZMod.finEquiv 3 (Fin.cast (T.triangleBoundary_length t) i)) := by
  unfold triangleBoundary
  erw [List.get_ofFn]
theorem triangleBoundary_get_edge (t : T.Triangle)
    (i : Fin (T.triangleBoundary t).length) :
    ((T.triangleBoundary t).get i).edge =
      T.toIntrinsic.faceEdge t
        (ZMod.finEquiv 3 (Fin.cast (T.triangleBoundary_length t) i)) := by
  rw [T.triangleBoundary_get]
  exact T.orientedFaceEdge_edge _ _
theorem edge_subset_of_mem_triangleBoundary {t : T.Triangle} {oe : OrientedEdge T.Edge}
    (hoe : oe ∈ T.triangleBoundary t) : oe.edge.1 ⊆ t.1 := by
  rw [triangleBoundary, List.mem_ofFn'] at hoe
  rcases hoe with ⟨i, rfl⟩
  rw [T.orientedFaceEdge_edge]
  exact T.toIntrinsic.faceEdge_subset_face t (ZMod.finEquiv 3 i)
theorem mem_map_edge_triangleBoundary_iff (t : T.Triangle) (e : T.Edge) :
    e ∈ (T.triangleBoundary t).map OrientedEdge.edge ↔ e.1 ⊆ t.1 := by
  constructor
  · rw [List.mem_map]
    rintro ⟨oe, hoe, rfl⟩
    exact T.edge_subset_of_mem_triangleBoundary hoe
  · intro he
    obtain ⟨i, hi⟩ := T.toIntrinsic.exists_faceEdge_eq_of_subset t e he
    have hmem : T.orientedFaceEdge t i ∈ T.triangleBoundary t := by
      rw [triangleBoundary, List.mem_ofFn']
      refine ⟨(ZMod.finEquiv 3).symm i, ?_⟩
      exact congrArg (T.orientedFaceEdge t)
        ((ZMod.finEquiv 3).apply_symm_apply i)
    rw [List.mem_map]
    refine ⟨T.orientedFaceEdge t i, hmem, ?_⟩
    rw [T.orientedFaceEdge_edge, hi]
theorem triangleBoundary_edge_get_injective (t : T.Triangle) :
    Function.Injective fun i : Fin (T.triangleBoundary t).length =>
      ((T.triangleBoundary t).get i).edge := by
  intro i j hij
  change ((T.triangleBoundary t).get i).edge =
    ((T.triangleBoundary t).get j).edge at hij
  rw [T.triangleBoundary_get_edge, T.triangleBoundary_get_edge] at hij
  have hz : ZMod.finEquiv 3 (Fin.cast (T.triangleBoundary_length t) i) =
      ZMod.finEquiv 3 (Fin.cast (T.triangleBoundary_length t) j) :=
    T.toIntrinsic.faceEdge_injective t hij
  have hf : Fin.cast (T.triangleBoundary_length t) i =
      Fin.cast (T.triangleBoundary_length t) j :=
    (ZMod.finEquiv 3).injective hz
  exact Fin.cast_injective _ hf
noncomputable def toFiniteSurfaceTriangulation : FiniteSurfaceTriangulation S where
  Vertex := T.Vertex
  Edge := T.Edge
  Triangle := T.Triangle
  vertexFintype := T.vertexFintype
  vertexDecidableEq := T.vertexDecidableEq
  edgeFintype := inferInstance
  triangleFintype := inferInstance
  realization := T.realization
  realizationTop := inferInstance
  edgeVertices := fun e => e.1
  triangleVertices := fun t => t.1
  edgeSource := T.edgeSource
  edgeTarget := T.edgeTarget
  triangleBoundary := T.triangleBoundary
  edgeIsBoundary := fun e => T.IsBoundaryEdge e
  isSurfaceTriangulation :=
    { edge_card := T.edge_card
      triangle_card := T.triangle_card
      edgeSource_mem := T.edgeSource_mem
      edgeTarget_mem := T.edgeTarget_mem
      edgeSource_ne_edgeTarget := T.edgeSource_ne_edgeTarget
      boundary_edge_vertices_subset := fun _t _oe hoe =>
        T.edge_subset_of_mem_triangleBoundary hoe }
  homeomorphSurface := ⟨T.homeo⟩
private theorem boundaryPosition_eq_of_fst_eq_of_edge_eq
    {o p : T.toFiniteSurfaceTriangulation.BoundaryPosition}
    (hface : o.1 = p.1) (hedge : o.edge = p.edge) : o = p := by
  rcases o with ⟨f, i⟩
  rcases p with ⟨g, j⟩
  simp only at hface
  subst g
  change ((T.triangleBoundary f).get i).edge =
    ((T.triangleBoundary f).get j).edge at hedge
  have hij : i = j := T.triangleBoundary_edge_get_injective f hedge
  subst j
  rfl
private theorem powersetCard_eq_of_boundary_rotated
    {f g : T.Triangle}
    (hrot : (T.triangleBoundary f).IsRotated (T.triangleBoundary g)) :
    f.1.powersetCard 2 = g.1.powersetCard 2 := by
  ext e
  constructor
  · intro he
    let E : T.Edge := ⟨e, T.mem_edges_of_subset_face f.2
      (Finset.mem_powersetCard.mp he).1
      (Finset.mem_powersetCard.mp he).2⟩
    have hmemf : E ∈ (T.triangleBoundary f).map OrientedEdge.edge :=
      (T.mem_map_edge_triangleBoundary_iff f E).mpr
        (Finset.mem_powersetCard.mp he).1
    have hmemg : E ∈ (T.triangleBoundary g).map OrientedEdge.edge :=
      (hrot.map OrientedEdge.edge).mem_iff.mp hmemf
    exact Finset.mem_powersetCard.mpr ⟨
      (T.mem_map_edge_triangleBoundary_iff g E).mp hmemg,
      (Finset.mem_powersetCard.mp he).2⟩
  · intro he
    let E : T.Edge := ⟨e, T.mem_edges_of_subset_face g.2
      (Finset.mem_powersetCard.mp he).1
      (Finset.mem_powersetCard.mp he).2⟩
    have hmemg : E ∈ (T.triangleBoundary g).map OrientedEdge.edge :=
      (T.mem_map_edge_triangleBoundary_iff g E).mpr
        (Finset.mem_powersetCard.mp he).1
    have hmemf : E ∈ (T.triangleBoundary f).map OrientedEdge.edge :=
      (hrot.map OrientedEdge.edge).mem_iff.mpr hmemg
    exact Finset.mem_powersetCard.mpr ⟨
      (T.mem_map_edge_triangleBoundary_iff f E).mp hmemf,
      (Finset.mem_powersetCard.mp he).2⟩
private theorem faceAdjacent_to_triangleAdjacent
    {f g : TriangleFamily.Face T.faces}
    (hfg : TriangleFamily.FaceAdjacent T.faces f g) :
    T.toFiniteSurfaceTriangulation.TriangleAdjacent f g := by
  rcases hfg with ⟨e, hecard, hef, heg⟩
  let E : T.Edge := ⟨e, T.mem_edges_of_subset_face f.2 hef hecard⟩
  have hmemf : E ∈ (T.triangleBoundary f).map OrientedEdge.edge :=
    (T.mem_map_edge_triangleBoundary_iff f E).mpr hef
  have hmemg : E ∈ (T.triangleBoundary g).map OrientedEdge.edge :=
    (T.mem_map_edge_triangleBoundary_iff g E).mpr heg
  rw [List.mem_map] at hmemf hmemg
  rcases hmemf with ⟨df, hdf, hdfE⟩
  rcases hmemg with ⟨dg, hdg, hdgE⟩
  exact ⟨df, hdf, dg, hdg, hdfE.trans hdgE.symm⟩
theorem incidenceCertificate_of_surfaceIncidence
    (h : T.SurfaceIncidence) :
    T.toFiniteSurfaceTriangulation.IncidenceCertificate := by
  classical
  refine {
    triangle_nonempty := ?_
    boundary_rotated_injective := ?_
    edge_used := ?_
    edge_valence_le_two := ?_
    dual_connected := ?_ }
  · rcases h.faces_nonempty with ⟨t, ht⟩
    exact ⟨⟨t, ht⟩⟩
  · intro f g hrot
    apply Subtype.ext
    exact Finset.eq_of_powersetCard_eq
      ((T.triangle_card f).trans (T.triangle_card g).symm)
      (by decide) (by simp [T.triangle_card f])
      (T.powersetCard_eq_of_boundary_rotated hrot)
  · intro e
    rcases Finset.mem_biUnion.mp e.2 with ⟨t, ht, hep⟩
    let f : T.toFiniteSurfaceTriangulation.Triangle := ⟨t, ht⟩
    have hmem : e ∈
        (T.toFiniteSurfaceTriangulation.triangleBoundary f).map
          OrientedEdge.edge := by
      change e ∈
        (T.triangleBoundary (⟨t, ht⟩ : T.Triangle)).map
          OrientedEdge.edge
      exact (T.mem_map_edge_triangleBoundary_iff _ _).mpr
        (Finset.mem_powersetCard.mp hep).1
    rw [List.mem_map] at hmem
    rcases hmem with ⟨oe, hoe, hoeEdge⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hoe
    refine ⟨⟨f, i⟩, ?_⟩
    simp only [FiniteSurfaceTriangulation.BoundaryPosition.edge,
      FiniteSurfaceTriangulation.BoundaryPosition.orientedEdge, hi]
    exact hoeEdge
  · intro e o₀ o₁ o₂ ho₀ ho₁ ho₂
    by_contra hdistinct
    simp only [not_or] at hdistinct
    rcases hdistinct with ⟨ho₀₁, ho₀₂, ho₁₂⟩
    have hf₀₁ : o₀.1 ≠ o₁.1 := fun hfaces ↦
      ho₀₁ (T.boundaryPosition_eq_of_fst_eq_of_edge_eq hfaces
        (ho₀.trans ho₁.symm))
    have hf₀₂ : o₀.1 ≠ o₂.1 := fun hfaces ↦
      ho₀₂ (T.boundaryPosition_eq_of_fst_eq_of_edge_eq hfaces
        (ho₀.trans ho₂.symm))
    have hf₁₂ : o₁.1 ≠ o₂.1 := fun hfaces ↦
      ho₁₂ (T.boundaryPosition_eq_of_fst_eq_of_edge_eq hfaces
        (ho₁.trans ho₂.symm))
    have hs₀ : e.1 ⊆ o₀.1.1 := by
      rw [← ho₀]
      exact T.edge_subset_of_mem_triangleBoundary
        (List.get_mem (T.triangleBoundary o₀.1) o₀.2)
    have hs₁ : e.1 ⊆ o₁.1.1 := by
      rw [← ho₁]
      exact T.edge_subset_of_mem_triangleBoundary
        (List.get_mem (T.triangleBoundary o₁.1) o₁.2)
    have hs₂ : e.1 ⊆ o₂.1.1 := by
      rw [← ho₂]
      exact T.edge_subset_of_mem_triangleBoundary
        (List.get_mem (T.triangleBoundary o₂.1) o₂.2)
    have hm₀ : o₀.1.1 ∈ T.faces.filter fun t ↦ e.1 ⊆ t :=
      Finset.mem_filter.mpr ⟨o₀.1.2, hs₀⟩
    have hm₁ : o₁.1.1 ∈ T.faces.filter fun t ↦ e.1 ⊆ t :=
      Finset.mem_filter.mpr ⟨o₁.1.2, hs₁⟩
    have hm₂ : o₂.1.1 ∈ T.faces.filter fun t ↦ e.1 ⊆ t :=
      Finset.mem_filter.mpr ⟨o₂.1.2, hs₂⟩
    have hv₀₁ : o₀.1.1 ≠ o₁.1.1 := fun hv ↦ hf₀₁ (Subtype.ext hv)
    have hv₀₂ : o₀.1.1 ≠ o₂.1.1 := fun hv ↦ hf₀₂ (Subtype.ext hv)
    have hv₁₂ : o₁.1.1 ≠ o₂.1.1 := fun hv ↦ hf₁₂ (Subtype.ext hv)
    have hthree : 2 < (T.faces.filter fun t ↦ e.1 ⊆ t).card :=
      Finset.two_lt_card_iff.mpr
        ⟨o₀.1.1, o₁.1.1, o₂.1.1, hm₀, hm₁, hm₂,
          hv₀₁, hv₀₂, hv₁₂⟩
    have heEdges : e.1 ∈ TriangleFamily.edges T.faces := by
      exact e.2
    exact (Nat.not_lt_of_ge (h.edge_valence_le_two e.1 heEdges)) hthree
  · intro f g
    apply Relation.ReflTransGen.mono (fun _ _ ↦ T.faceAdjacent_to_triangleAdjacent)
    exact h.dual_connected f g
end GeometricTriangulation
section EvalHypotheses
open scoped Manifold
variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
end EvalHypotheses
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.CellComplex -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
namespace IsSurfaceValid
end IsSurfaceValid
inductive SignedDart (α : Type*) where
  | pos : α → SignedDart α
  | neg : α → SignedDart α
deriving DecidableEq, Repr, Fintype
namespace SignedDart
def flip {α : Type*} : SignedDart α → SignedDart α
  | pos a => neg a
  | neg a => pos a
end SignedDart
def signedDartOfOrientedEdge {Edge : Type*} :
    OrientedEdge Edge → SignedDart Edge
  | OrientedEdge.pos e => SignedDart.pos e
  | OrientedEdge.neg e => SignedDart.neg e
end SurfaceCellComplex
namespace FiniteSurfaceTriangulation
variable {S : Type*} [TopologicalSpace S]
end FiniteSurfaceTriangulation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.SignedPresentation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
namespace SignedDart
def mapEquiv {α β : Type*} (e : α ≃ β) : SignedDart α ≃ SignedDart β where
  toFun
    | .pos a => .pos (e a)
    | .neg a => .neg (e a)
  invFun
    | .pos b => .pos (e.symm b)
    | .neg b => .neg (e.symm b)
  left_inv := by
    intro d
    cases d <;> simp
  right_inv := by
    intro d
    cases d <;> simp
end SignedDart
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicPresentation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open scoped BigOperators
structure FiniteCyclicPresentation where
  edgeCount : ℕ
  faces : List (List (SurfaceCellComplex.SignedDart (Fin edgeCount)))
namespace FiniteCyclicPresentation
open SurfaceCellComplex
abbrev Edge (P : FiniteCyclicPresentation) :=
  Fin P.edgeCount
abbrev Dart (P : FiniteCyclicPresentation) :=
  SignedDart P.Edge
abbrev Face (P : FiniteCyclicPresentation) :=
  Fin P.faces.length
def boundary (P : FiniteCyclicPresentation) (f : P.Face) : List P.Dart :=
  P.faces.get f
def edgeOfDart {α : Type*} : SignedDart α → α
  | .pos e => e
  | .neg e => e
namespace EdgeRelabeling
end EdgeRelabeling
namespace OrientedFace
end OrientedFace
def faceEdgeMultiplicity (P : FiniteCyclicPresentation) (f : P.Face) (e : P.Edge) : ℕ :=
  ((P.boundary f).map edgeOfDart).count e
def edgeMultiplicity (P : FiniteCyclicPresentation) (e : P.Edge) : ℕ :=
  ∑ f : P.Face, P.faceEdgeMultiplicity f e
def IsBoundaryEdge (P : FiniteCyclicPresentation) (e : P.Edge) : Prop :=
  P.edgeMultiplicity e = 1
def IsSurfaceValid (P : FiniteCyclicPresentation) : Prop :=
  Nonempty P.Face ∧
    (∀ f, P.boundary f ≠ []) ∧
    (∀ f g, (P.boundary f).IsRotated (P.boundary g) → f = g) ∧
    ∀ e, P.edgeMultiplicity e = 1 ∨ P.edgeMultiplicity e = 2
def FaceAdjacent (P : FiniteCyclicPresentation) (f g : P.Face) : Prop :=
  ∃ e : P.Edge,
    e ∈ (P.boundary f).map edgeOfDart ∧ e ∈ (P.boundary g).map edgeOfDart
def IsConnected (P : FiniteCyclicPresentation) : Prop :=
  Nonempty P.Face ∧ ∀ f g, Relation.ReflTransGen P.FaceAdjacent f g
namespace PresentationIso
end PresentationIso
namespace SignedPresentationIso
end SignedPresentationIso
namespace SignedPresentationIso
end SignedPresentationIso
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.PolygonalQuotient -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
structure PolygonCell (_n : ℕ) where
  val : ℂ
  property : val ∈ Metric.closedBall (0 : ℂ) 1
namespace PolygonCell
instance (n : ℕ) : CoeOut (PolygonCell n) ℂ :=
  ⟨val⟩
theorem ext {n : ℕ} {x y : PolygonCell n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp_all
noncomputable instance (n : ℕ) : TopologicalSpace (PolygonCell n) :=
  TopologicalSpace.induced val inferInstance
theorem continuous_val {n : ℕ} : Continuous (fun x : PolygonCell n => x.val) :=
  continuous_induced_dom
noncomputable def castHomeomorph {m n : ℕ} (h : m = n) :
    PolygonCell m ≃ₜ PolygonCell n := by
  subst n
  exact Homeomorph.refl _
def ofCircle (n : ℕ) : C(Circle, PolygonCell n) where
  toFun z := ⟨z, by
    rw [Metric.mem_closedBall]
    exact z.property.le⟩
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
noncomputable def sideAngle {n : ℕ} (i : Fin n) (t : unitInterval) : ℝ :=
  2 * Real.pi * ((i.val : ℝ) + t) / n
theorem continuous_sideAngle {n : ℕ} (i : Fin n) : Continuous (sideAngle i) := by
  unfold sideAngle
  fun_prop
noncomputable def side {n : ℕ} (i : Fin n) : C(unitInterval, PolygonCell n) where
  toFun t := ofCircle n (Circle.exp (sideAngle i t))
  continuous_toFun :=
    (ofCircle n).continuous.comp (Circle.exp.continuous.comp (continuous_sideAngle i))
theorem castHomeomorph_side {m n : ℕ} (h : m = n) (i : Fin m)
    (t : unitInterval) :
    castHomeomorph h (side i t) = side (Fin.cast h i) t := by
  subst n
  rfl
end PolygonCell
namespace PolygonGluing
universe u
abbrev PreRealization (Face : Type u) (sideCount : Face → ℕ) : Type u :=
  Σ f, PolygonCell (sideCount f)
structure Side (Face : Type u) (sideCount : Face → ℕ) where
  face : Face
  index : Fin (sideCount face)
namespace Side
noncomputable def point {Face : Type u} {sideCount : Face → ℕ}
    (s : Side Face sideCount) (t : unitInterval) : PreRealization Face sideCount :=
  ⟨s.face, PolygonCell.side s.index t⟩
end Side
inductive ParameterDirection where
  | same
  | opposite
deriving DecidableEq, Repr
namespace ParameterDirection
def homeomorph : ParameterDirection → (unitInterval ≃ₜ unitInterval)
  | same => Homeomorph.refl unitInterval
  | opposite => unitInterval.symmHomeomorph
@[simp]
theorem homeomorph_same_apply (t : unitInterval) : homeomorph same t = t :=
  rfl
theorem homeomorph_opposite_apply (t : unitInterval) :
    homeomorph opposite t = unitInterval.symm t :=
  rfl
end ParameterDirection
structure Identification (Face : Type u) (sideCount : Face → ℕ) where
  source : Side Face sideCount
  target : Side Face sideCount
  direction : ParameterDirection
namespace Identification
def parameter {Face : Type u} {sideCount : Face → ℕ}
    (identification : Identification Face sideCount) : unitInterval ≃ₜ unitInterval :=
  identification.direction.homeomorph
end Identification
inductive Generator {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    PreRealization Face sideCount → PreRealization Face sideCount → Prop
  | glue (identification : Identification Face sideCount)
      (h : identification ∈ identifications) (t : unitInterval) :
      Generator identifications (identification.source.point t)
        (identification.target.point (identification.parameter t))
def setoid {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    Setoid (PreRealization Face sideCount) :=
  Relation.EqvGen.setoid (Generator identifications)
theorem related_of_mem {Face : Type u} {sideCount : Face → ℕ}
    {identifications : Set (Identification Face sideCount)}
    (identification : Identification Face sideCount) (h : identification ∈ identifications)
    (t : unitInterval) :
    setoid identifications (identification.source.point t)
      (identification.target.point (identification.parameter t)) :=
  Relation.EqvGen.rel _ _ (Generator.glue identification h t)
abbrev Realization {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) : Type u :=
  Quotient (setoid identifications)
def mk {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    PreRealization Face sideCount → Realization identifications :=
  @Quotient.mk' _ (setoid identifications)
theorem continuous_mk {Face : Type u} {sideCount : Face → ℕ}
    (identifications : Set (Identification Face sideCount)) :
    Continuous (mk identifications) :=
  continuous_quotient_mk'
theorem mk_source_eq_mk_target {Face : Type u} {sideCount : Face → ℕ}
    {identifications : Set (Identification Face sideCount)}
    (identification : Identification Face sideCount) (h : identification ∈ identifications)
    (t : unitInterval) :
    mk identifications (identification.source.point t) =
      mk identifications (identification.target.point (identification.parameter t)) :=
  Quotient.sound (related_of_mem identification h t)
end PolygonGluing
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicRealization -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace FiniteCyclicPresentation
open scoped BigOperators
open SurfaceCellComplex
abbrev BoundaryOccurrence (P : FiniteCyclicPresentation) :=
  Σ f : P.Face, Fin (P.boundary f).length
instance boundaryOccurrenceFintype (P : FiniteCyclicPresentation) :
    Fintype P.BoundaryOccurrence :=
  inferInstance
namespace BoundaryOccurrence
def dart {P : FiniteCyclicPresentation} (o : P.BoundaryOccurrence) : P.Dart :=
  (P.boundary o.1).get o.2
def edge {P : FiniteCyclicPresentation} (o : P.BoundaryOccurrence) : P.Edge :=
  edgeOfDart o.dart
end BoundaryOccurrence
def occurrenceSide (P : FiniteCyclicPresentation) (o : P.BoundaryOccurrence) :
    PolygonGluing.Side P.Face fun f => (P.boundary f).length :=
  ⟨o.1, o.2⟩
noncomputable def edgeOccurrences (P : FiniteCyclicPresentation) (e : P.Edge) :
    Finset P.BoundaryOccurrence := by
  classical
  exact Finset.univ.filter fun o => o.edge = e
@[simp]
theorem mem_edgeOccurrences (P : FiniteCyclicPresentation) (e : P.Edge)
    (o : P.BoundaryOccurrence) :
    o ∈ P.edgeOccurrences e ↔ o.edge = e := by
  classical
  simp [edgeOccurrences]
private noncomputable def boundaryIndexCount
    (P : FiniteCyclicPresentation) (f : P.Face) (e : P.Edge) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (P.boundary f).length)).filter
    fun i => edgeOfDart ((P.boundary f).get i) = e).card
private theorem boundaryIndexCount_eq_faceEdgeMultiplicity
    (P : FiniteCyclicPresentation) (f : P.Face) (e : P.Edge) :
    P.boundaryIndexCount f e = P.faceEdgeMultiplicity f e := by
  classical
  unfold boundaryIndexCount faceEdgeMultiplicity
  let v : List.Vector P.Edge (P.boundary f).length :=
    List.Vector.ofFn fun i => edgeOfDart ((P.boundary f).get i)
  simpa [v, List.ofFn_comp'] using
    Fin.card_filter_univ_eq_vector_get_eq_count e v
theorem edgeMultiplicity_eq_card_edgeOccurrences
    (P : FiniteCyclicPresentation) (e : P.Edge) :
    P.edgeMultiplicity e = (P.edgeOccurrences e).card := by
  classical
  let allOccurrences : Finset P.BoundaryOccurrence :=
    (Finset.univ : Finset P.Face).sigma fun f =>
      (Finset.univ : Finset (Fin (P.boundary f).length))
  have hall : allOccurrences = Finset.univ := by
    ext o
    simp [allOccurrences]
  calc
    P.edgeMultiplicity e =
        ∑ f : P.Face, P.boundaryIndexCount f e := by
      unfold edgeMultiplicity
      apply Finset.sum_congr rfl
      intro f _hf
      exact (P.boundaryIndexCount_eq_faceEdgeMultiplicity f e).symm
    _ = (allOccurrences.filter fun o => o.edge = e).card := by
      unfold boundaryIndexCount
      rw [show allOccurrences =
          (Finset.univ : Finset P.Face).sigma fun f =>
            (Finset.univ : Finset (Fin (P.boundary f).length)) by
        rfl]
      rw [← Finset.card_sigma]
      congr 1
      ext o
      simp [BoundaryOccurrence.edge, BoundaryOccurrence.dart]
      exact ⟨fun he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,fun he => (Finset.mem_filter.mp he).2⟩
    _ = (P.edgeOccurrences e).card := by
      rw [hall]
      rfl
@[simp]
theorem card_edgeOccurrences (P : FiniteCyclicPresentation) (e : P.Edge) :
    (P.edgeOccurrences e).card = P.edgeMultiplicity e :=
  (P.edgeMultiplicity_eq_card_edgeOccurrences e).symm
theorem not_isBoundaryEdge_of_ne_of_edge_eq
    {P : FiniteCyclicPresentation} {o p : P.BoundaryOccurrence}
    (hop : o ≠ p) (hedge : p.edge = o.edge) :
    ¬P.IsBoundaryEdge o.edge := by
  intro hboundary
  have ho : o ∈ P.edgeOccurrences o.edge :=
    (P.mem_edgeOccurrences o.edge o).mpr rfl
  have hp : p ∈ P.edgeOccurrences o.edge :=
    (P.mem_edgeOccurrences o.edge p).mpr hedge
  have hcard : 1 < (P.edgeOccurrences o.edge).card :=
    Finset.one_lt_card.mpr ⟨o, ho, p, hp, hop⟩
  rw [P.card_edgeOccurrences, hboundary] at hcard
  omega
structure BoundaryPairing (P : FiniteCyclicPresentation) where
  source : P.BoundaryOccurrence
  target : P.BoundaryOccurrence
  source_ne_target : source ≠ target
  source_not_boundary : ¬P.IsBoundaryEdge source.edge
  target_not_boundary : ¬P.IsBoundaryEdge target.edge
  direction : PolygonGluing.ParameterDirection
  compatible :
    match direction with
    | .same => target.dart = source.dart
    | .opposite => target.dart = source.dart.flip
namespace IsSurfaceValid
end IsSurfaceValid
namespace BoundaryPairing
def identification {P : FiniteCyclicPresentation} (pairing : P.BoundaryPairing) :
    PolygonGluing.Identification P.Face fun f => (P.boundary f).length where
  source := P.occurrenceSide pairing.source
  target := P.occurrenceSide pairing.target
  direction := pairing.direction
end BoundaryPairing
def polygonalIdentifications
    (P : FiniteCyclicPresentation) (_valid : P.IsSurfaceValid) :
    Set (PolygonGluing.Identification P.Face fun f => (P.boundary f).length) :=
  Set.range BoundaryPairing.identification
@[simp]
theorem pairing_identification_mem
    {P : FiniteCyclicPresentation} (valid : P.IsSurfaceValid)
    (pairing : P.BoundaryPairing) :
    pairing.identification ∈ P.polygonalIdentifications valid :=
  ⟨pairing, rfl⟩
abbrev PolygonalPreRealization (P : FiniteCyclicPresentation) : Type :=
  PolygonGluing.PreRealization P.Face fun f => (P.boundary f).length
abbrev PolygonalGluingRel
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) :
    Setoid P.PolygonalPreRealization :=
  PolygonGluing.setoid (P.polygonalIdentifications valid)
abbrev PolygonalRealization
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) : Type :=
  PolygonGluing.Realization (P.polygonalIdentifications valid)
def polygonalMk
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) :
    P.PolygonalPreRealization → P.PolygonalRealization valid :=
  PolygonGluing.mk (P.polygonalIdentifications valid)
theorem continuous_polygonalMk
    (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) :
    Continuous (P.polygonalMk valid) :=
  PolygonGluing.continuous_mk (P.polygonalIdentifications valid)
theorem polygonalMk_pairing_eq
    {P : FiniteCyclicPresentation} (valid : P.IsSurfaceValid)
    (pairing : P.BoundaryPairing) (t : unitInterval) :
    P.polygonalMk valid (pairing.identification.source.point t) =
      P.polygonalMk valid
        (pairing.identification.target.point (pairing.identification.parameter t)) :=
  PolygonGluing.mk_source_eq_mk_target pairing.identification
    (pairing_identification_mem valid pairing) t
namespace RealizationEquivData
end RealizationEquivData
end FiniteCyclicPresentation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.FiniteCyclicTriangulation -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace SurfaceCellComplex
private def orientedEdgeSignedDartEquiv {Edge : Type*} :
    OrientedEdge Edge ≃ SignedDart Edge where
  toFun := signedDartOfOrientedEdge
  invFun
    | .pos e => .pos e
    | .neg e => .neg e
  left_inv := by
    intro d
    cases d <;> rfl
  right_inv := by
    intro d
    cases d <;> rfl
end SurfaceCellComplex
namespace FiniteSurfaceTriangulation
open SurfaceCellComplex
variable {S : Type*} [TopologicalSpace S]
noncomputable def finiteCyclicDartEquiv (T : FiniteSurfaceTriangulation S) :
    OrientedEdge T.Edge ≃ SignedDart (Fin (Fintype.card T.Edge)) :=
  SurfaceCellComplex.orientedEdgeSignedDartEquiv.trans
    (SignedDart.mapEquiv (Fintype.equivFin T.Edge))
@[simp]
theorem edgeOfDart_finiteCyclicDartEquiv
    (T : FiniteSurfaceTriangulation S) (d : OrientedEdge T.Edge) :
    FiniteCyclicPresentation.edgeOfDart (T.finiteCyclicDartEquiv d) =
      Fintype.equivFin T.Edge d.edge := by
  cases d <;> rfl
noncomputable abbrev toFiniteCyclicPresentation (T : FiniteSurfaceTriangulation S) :
    FiniteCyclicPresentation where
  edgeCount := Fintype.card T.Edge
  faces :=
    List.ofFn fun f : Fin (Fintype.card T.Triangle) =>
      (T.triangleBoundary ((Fintype.equivFin T.Triangle).symm f)).map
        T.finiteCyclicDartEquiv
theorem toFiniteCyclicPresentation_faces_length (T : FiniteSurfaceTriangulation S) :
    T.toFiniteCyclicPresentation.faces.length = Fintype.card T.Triangle := by
  simp [toFiniteCyclicPresentation]
noncomputable def finiteCyclicEdgeEquiv (T : FiniteSurfaceTriangulation S) :
    T.Edge ≃ T.toFiniteCyclicPresentation.Edge := by
  change T.Edge ≃ Fin (Fintype.card T.Edge)
  exact Fintype.equivFin T.Edge
theorem edgeOfDart_finiteCyclicDartEquiv_eq_edgeEquiv
    (T : FiniteSurfaceTriangulation S) (d : OrientedEdge T.Edge) :
    FiniteCyclicPresentation.edgeOfDart (T.finiteCyclicDartEquiv d) =
      T.finiteCyclicEdgeEquiv d.edge := by
  change FiniteCyclicPresentation.edgeOfDart (T.finiteCyclicDartEquiv d) =
    Fintype.equivFin T.Edge d.edge
  exact T.edgeOfDart_finiteCyclicDartEquiv d
noncomputable def finiteCyclicFaceEquiv (T : FiniteSurfaceTriangulation S) :
    T.Triangle ≃ T.toFiniteCyclicPresentation.Face :=
  (Fintype.equivFin T.Triangle).trans
    (Fin.castOrderIso T.toFiniteCyclicPresentation_faces_length.symm).toEquiv
theorem toFiniteCyclicPresentation_boundary_faceEquiv
    (T : FiniteSurfaceTriangulation S) (f : T.Triangle) :
    T.toFiniteCyclicPresentation.boundary (T.finiteCyclicFaceEquiv f) =
      (T.triangleBoundary f).map T.finiteCyclicDartEquiv := by
  simp [FiniteCyclicPresentation.boundary, toFiniteCyclicPresentation,
    finiteCyclicFaceEquiv]
theorem toFiniteCyclicPresentation_boundary_faceEquiv_length
    (T : FiniteSurfaceTriangulation S) (f : T.Triangle) :
    (T.toFiniteCyclicPresentation.boundary (T.finiteCyclicFaceEquiv f)).length =
      (T.triangleBoundary f).length := by
  rw [T.toFiniteCyclicPresentation_boundary_faceEquiv]
  simp
theorem toFiniteCyclicPresentation_boundary_faceEquiv_get
    (T : FiniteSurfaceTriangulation S) (f : T.Triangle)
    (i : Fin
      (T.toFiniteCyclicPresentation.boundary (T.finiteCyclicFaceEquiv f)).length) :
    (T.toFiniteCyclicPresentation.boundary (T.finiteCyclicFaceEquiv f)).get i =
      T.finiteCyclicDartEquiv
        ((T.triangleBoundary f).get
          (Fin.cast (T.toFiniteCyclicPresentation_boundary_faceEquiv_length f) i)) := by
  simp only [List.get_eq_getElem,T.toFiniteCyclicPresentation_boundary_faceEquiv,List.getElem_map,Fin.val_cast]
noncomputable def finiteCyclicOccurrenceEquiv (T : FiniteSurfaceTriangulation S) :
    T.BoundaryPosition ≃
      (Σ f : T.toFiniteCyclicPresentation.Face,
        Fin (T.toFiniteCyclicPresentation.boundary f).length) :=
  Equiv.sigmaCongr T.finiteCyclicFaceEquiv fun f =>
    (Fin.castOrderIso
      (T.toFiniteCyclicPresentation_boundary_faceEquiv_length f).symm).toEquiv
theorem finiteCyclicOccurrenceEquiv_dart
    (T : FiniteSurfaceTriangulation S) (o : T.BoundaryPosition) :
    (T.toFiniteCyclicPresentation.boundary
      (T.finiteCyclicOccurrenceEquiv o).1).get
        (T.finiteCyclicOccurrenceEquiv o).2 =
      T.finiteCyclicDartEquiv o.orientedEdge := by
  rcases o with ⟨f, i⟩
  change (T.toFiniteCyclicPresentation.boundary
      (T.finiteCyclicFaceEquiv f)).get
        (Fin.cast
          (T.toFiniteCyclicPresentation_boundary_faceEquiv_length f).symm i) =
    T.finiteCyclicDartEquiv ((T.triangleBoundary f).get i)
  rw [T.toFiniteCyclicPresentation_boundary_faceEquiv_get]
  congr
noncomputable def boundaryEdgeCount
    (T : FiniteSurfaceTriangulation S) (f : T.Triangle) (e : T.Edge) : ℕ := by
  classical
  exact ((T.triangleBoundary f).map OrientedEdge.edge).count e
noncomputable def edgeOccurrenceCount
    (T : FiniteSurfaceTriangulation S) (e : T.Edge) : ℕ := by
  classical
  exact ((Finset.univ : Finset T.BoundaryPosition).filter fun o => o.edge = e).card
private noncomputable def boundaryIndexCount
    (T : FiniteSurfaceTriangulation S) (f : T.Triangle) (e : T.Edge) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (T.triangleBoundary f).length)).filter
    fun i => ((T.triangleBoundary f).get i).edge = e).card
@[simp]
theorem toFiniteCyclicPresentation_faceEdgeMultiplicity
    (T : FiniteSurfaceTriangulation S) (f : T.Triangle) (e : T.Edge) :
    T.toFiniteCyclicPresentation.faceEdgeMultiplicity
        (T.finiteCyclicFaceEquiv f) (T.finiteCyclicEdgeEquiv e) =
      T.boundaryEdgeCount f e := by
  classical
  unfold boundaryEdgeCount
  change
    ((T.toFiniteCyclicPresentation.boundary (T.finiteCyclicFaceEquiv f)).map
      FiniteCyclicPresentation.edgeOfDart).count (Fintype.equivFin T.Edge e) =
        ((T.triangleBoundary f).map OrientedEdge.edge).count e
  rw [T.toFiniteCyclicPresentation_boundary_faceEquiv]
  have hmap :
      ((T.triangleBoundary f).map T.finiteCyclicDartEquiv).map
          FiniteCyclicPresentation.edgeOfDart =
        ((T.triangleBoundary f).map OrientedEdge.edge).map
          T.finiteCyclicEdgeEquiv := by
    simp [List.map_map, finiteCyclicEdgeEquiv]
  rw [hmap]
  exact List.count_map_of_injective
    ((T.triangleBoundary f).map OrientedEdge.edge)
    T.finiteCyclicEdgeEquiv T.finiteCyclicEdgeEquiv.injective e
private theorem boundaryIndex_card_eq_boundaryEdgeCount
    (T : FiniteSurfaceTriangulation S) (f : T.Triangle) (e : T.Edge) :
    T.boundaryIndexCount f e = T.boundaryEdgeCount f e := by
  classical
  unfold boundaryIndexCount boundaryEdgeCount
  let v : List.Vector T.Edge (T.triangleBoundary f).length :=
    List.Vector.ofFn fun i => ((T.triangleBoundary f).get i).edge
  simpa [v, List.ofFn_comp'] using
    Fin.card_filter_univ_eq_vector_get_eq_count e v
private theorem sum_boundaryEdgeCount_eq_edgeOccurrenceCount
    (T : FiniteSurfaceTriangulation S) (e : T.Edge) :
    (∑ f : T.Triangle, T.boundaryEdgeCount f e) = T.edgeOccurrenceCount e := by
  classical
  unfold edgeOccurrenceCount
  let allPositions : Finset T.BoundaryPosition :=
    (Finset.univ : Finset T.Triangle).sigma fun f =>
      (Finset.univ : Finset (Fin (T.triangleBoundary f).length))
  have hall : allPositions = Finset.univ := by
    ext o
    simp [allPositions]
  calc
    (∑ f : T.Triangle, T.boundaryEdgeCount f e) =
        ∑ f : T.Triangle,
          T.boundaryIndexCount f e := by
      apply Finset.sum_congr rfl
      intro f _hf
      exact (T.boundaryIndex_card_eq_boundaryEdgeCount f e).symm
    _ = (allPositions.filter fun o => o.edge = e).card := by
      unfold boundaryIndexCount
      rw [show allPositions =
          (Finset.univ : Finset T.Triangle).sigma fun f =>
            (Finset.univ : Finset (Fin (T.triangleBoundary f).length)) by
        rfl]
      rw [← Finset.card_sigma]
      congr 1
      ext o
      simp [FiniteSurfaceTriangulation.BoundaryPosition.edge,
        FiniteSurfaceTriangulation.BoundaryPosition.orientedEdge]
      exact ⟨fun he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,fun he => (Finset.mem_filter.mp he).2⟩
    _ = ((Finset.univ : Finset T.BoundaryPosition).filter fun o => o.edge = e).card := by
      rw [hall]
theorem toFiniteCyclicPresentation_edgeMultiplicity
    (T : FiniteSurfaceTriangulation S) (e : T.Edge) :
    T.toFiniteCyclicPresentation.edgeMultiplicity (T.finiteCyclicEdgeEquiv e) =
      T.edgeOccurrenceCount e := by
  classical
  unfold FiniteCyclicPresentation.edgeMultiplicity
  calc
    (∑ f : T.toFiniteCyclicPresentation.Face,
        T.toFiniteCyclicPresentation.faceEdgeMultiplicity f
          (T.finiteCyclicEdgeEquiv e)) =
        ∑ f : T.Triangle,
          T.toFiniteCyclicPresentation.faceEdgeMultiplicity
            (T.finiteCyclicFaceEquiv f) (T.finiteCyclicEdgeEquiv e) := by
      exact (Fintype.sum_equiv T.finiteCyclicFaceEquiv _ _ fun _ => rfl).symm
    _ = ∑ f : T.Triangle,
        T.boundaryEdgeCount f e := by
      apply Finset.sum_congr rfl
      intro f _hf
      exact T.toFiniteCyclicPresentation_faceEdgeMultiplicity f e
    _ = T.edgeOccurrenceCount e :=
      T.sum_boundaryEdgeCount_eq_edgeOccurrenceCount e
private theorem edgeOccurrenceCount_eq_one_or_two
    {T : FiniteSurfaceTriangulation S} (h : T.IncidenceCertificate) (e : T.Edge) :
    T.edgeOccurrenceCount e = 1 ∨ T.edgeOccurrenceCount e = 2 := by
  classical
  unfold edgeOccurrenceCount
  let occurrences :=
    (Finset.univ : Finset T.BoundaryPosition).filter fun o => o.edge = e
  obtain ⟨o, ho⟩ := h.edge_used e
  have homem : o ∈ occurrences := by
    simp [occurrences, ho]
  have hpos : 0 < occurrences.card :=
    Finset.card_pos.mpr ⟨o, homem⟩
  have hle : occurrences.card ≤ 2 := by
    by_contra hnot
    have hgt : 2 < occurrences.card := by
      omega
    obtain ⟨o₀, o₁, o₂, ho₀, ho₁, ho₂, h₀₁, h₀₂, h₁₂⟩ :=
      Finset.two_lt_card_iff.mp hgt
    have hedge₀ : o₀.edge = e := (Finset.mem_filter.mp ho₀).2
    have hedge₁ : o₁.edge = e := (Finset.mem_filter.mp ho₁).2
    have hedge₂ : o₂.edge = e := (Finset.mem_filter.mp ho₂).2
    rcases h.edge_valence_le_two e o₀ o₁ o₂ hedge₀ hedge₁ hedge₂ with
      h₀₁' | h₀₂' | h₁₂'
    · exact h₀₁ h₀₁'
    · exact h₀₂ h₀₂'
    · exact h₁₂ h₁₂'
  change occurrences.card = 1 ∨ occurrences.card = 2
  omega
private theorem triangleAdjacent_to_finiteCyclicFaceAdjacent
    (T : FiniteSurfaceTriangulation S) {f g : T.Triangle}
    (h : T.TriangleAdjacent f g) :
    T.toFiniteCyclicPresentation.FaceAdjacent
      (T.finiteCyclicFaceEquiv f) (T.finiteCyclicFaceEquiv g) := by
  rcases h with ⟨df, hdf, dg, hdg, hedge⟩
  refine ⟨T.finiteCyclicEdgeEquiv df.edge, ?_, ?_⟩
  · rw [T.toFiniteCyclicPresentation_boundary_faceEquiv]
    rw [List.map_map, List.mem_map]
    exact ⟨df, hdf, T.edgeOfDart_finiteCyclicDartEquiv_eq_edgeEquiv df⟩
  · rw [T.toFiniteCyclicPresentation_boundary_faceEquiv]
    rw [List.map_map, List.mem_map]
    refine ⟨dg, hdg, ?_⟩
    change FiniteCyclicPresentation.edgeOfDart
      (T.finiteCyclicDartEquiv dg) = T.finiteCyclicEdgeEquiv df.edge
    rw [T.edgeOfDart_finiteCyclicDartEquiv_eq_edgeEquiv, hedge]
theorem toFiniteCyclicPresentation_isSurfaceValid
    (T : FiniteSurfaceTriangulation S) (h : T.IncidenceCertificate)
    (hboundary : ∀ f, T.triangleBoundary f ≠ []) :
    T.toFiniteCyclicPresentation.IsSurfaceValid := by
  classical
  refine ⟨Nonempty.map T.finiteCyclicFaceEquiv h.triangle_nonempty, ?_, ?_, ?_⟩
  · intro f
    rw [← T.finiteCyclicFaceEquiv.apply_symm_apply f]
    rw [T.toFiniteCyclicPresentation_boundary_faceEquiv]
    simpa using hboundary (T.finiteCyclicFaceEquiv.symm f)
  · intro f g hrot
    let f' := T.finiteCyclicFaceEquiv.symm f
    let g' := T.finiteCyclicFaceEquiv.symm g
    have hf : f = T.finiteCyclicFaceEquiv f' :=
      (T.finiteCyclicFaceEquiv.apply_symm_apply f).symm
    have hg : g = T.finiteCyclicFaceEquiv g' :=
      (T.finiteCyclicFaceEquiv.apply_symm_apply g).symm
    have hrot' :
        ((T.triangleBoundary f').map T.finiteCyclicDartEquiv).IsRotated
          ((T.triangleBoundary g').map T.finiteCyclicDartEquiv) := by
      rw [hf, hg, T.toFiniteCyclicPresentation_boundary_faceEquiv,
        T.toFiniteCyclicPresentation_boundary_faceEquiv] at hrot
      exact hrot
    have horiginal :
        (T.triangleBoundary f').IsRotated (T.triangleBoundary g') := by
      simpa only [List.map_map, Equiv.symm_comp_self, List.map_id] using
        hrot'.map T.finiteCyclicDartEquiv.symm
    have hfg : f' = g' := h.boundary_rotated_injective f' g' horiginal
    calc
      f = T.finiteCyclicFaceEquiv f' :=
        (T.finiteCyclicFaceEquiv.apply_symm_apply f).symm
      _ = T.finiteCyclicFaceEquiv g' := congrArg T.finiteCyclicFaceEquiv hfg
      _ = g := T.finiteCyclicFaceEquiv.apply_symm_apply g
  · intro e
    let e' := T.finiteCyclicEdgeEquiv.symm e
    have hmultiplicity :=
      T.toFiniteCyclicPresentation_edgeMultiplicity e'
    have hcard := edgeOccurrenceCount_eq_one_or_two h e'
    rw [T.finiteCyclicEdgeEquiv.apply_symm_apply e] at hmultiplicity
    exact hmultiplicity.symm ▸ hcard
theorem toFiniteCyclicPresentation_isConnected
    (T : FiniteSurfaceTriangulation S) (h : T.IncidenceCertificate) :
    T.toFiniteCyclicPresentation.IsConnected := by
  refine ⟨Nonempty.map T.finiteCyclicFaceEquiv h.triangle_nonempty, ?_⟩
  intro f g
  let f' := T.finiteCyclicFaceEquiv.symm f
  let g' := T.finiteCyclicFaceEquiv.symm g
  have hpath :
      Relation.ReflTransGen T.toFiniteCyclicPresentation.FaceAdjacent
        (T.finiteCyclicFaceEquiv f') (T.finiteCyclicFaceEquiv g') :=
    Relation.ReflTransGen.lift T.finiteCyclicFaceEquiv
      (fun _ _ hadj => T.triangleAdjacent_to_finiteCyclicFaceAdjacent hadj)
      f' g'
      (h.dual_connected f' g')
  simpa [f', g'] using hpath
end FiniteSurfaceTriangulation
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S]
noncomputable abbrev toFiniteCyclicPresentation (T : GeometricTriangulation S) :
    FiniteCyclicPresentation :=
  T.toFiniteSurfaceTriangulation.toFiniteCyclicPresentation
theorem toFiniteCyclicPresentation_isSurfaceValid
    (T : GeometricTriangulation S) (h : T.SurfaceIncidence) :
    T.toFiniteCyclicPresentation.IsSurfaceValid := by
  apply T.toFiniteSurfaceTriangulation.toFiniteCyclicPresentation_isSurfaceValid
    (T.incidenceCertificate_of_surfaceIncidence h)
  intro f
  change T.triangleBoundary f ≠ []
  exact List.ne_nil_of_length_pos (by erw [T.triangleBoundary_length]; decide)
theorem toFiniteCyclicPresentation_isConnected
    (T : GeometricTriangulation S) (h : T.SurfaceIncidence) :
    T.toFiniteCyclicPresentation.IsConnected :=
  T.toFiniteSurfaceTriangulation.toFiniteCyclicPresentation_isConnected
    (T.incidenceCertificate_of_surfaceIncidence h)
theorem toFiniteCyclicPresentation_valid_and_connected
    (T : GeometricTriangulation S) (h : T.SurfaceIncidence) :
    T.toFiniteCyclicPresentation.IsSurfaceValid ∧
      T.toFiniteCyclicPresentation.IsConnected :=
  ⟨T.toFiniteCyclicPresentation_isSurfaceValid h,
    T.toFiniteCyclicPresentation_isConnected h⟩
end GeometricTriangulation
section EvalHypotheses
open scoped Manifold
variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
include S
end EvalHypotheses
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.StrongVertexStar -/
section
open Set Topology
open scoped Manifold
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
private noncomputable def realizationVertex
    (v : T.Vertex) (f : T.Triangle) (hvf : v ∈ f.1) :
    T.realization :=
  ⟨Pi.single v 1, single_mem_stdSimplex ℝ v, by
    refine ⟨f.1, f.2, ?_⟩
    intro w hw
    have hwv : w ≠ v := by
      intro h
      subst w
      exact hw hvf
    simp [hwv]⟩
private noncomputable def approachRatio (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
private theorem approachRatio_pos (n : ℕ) : 0 < approachRatio n := by
  unfold approachRatio
  positivity
private theorem approachRatio_lt_one (n : ℕ) : approachRatio n < 1 := by
  unfold approachRatio
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
    exact (div_le_one (by positivity)).2 hn
  nlinarith
private theorem tendsto_approachRatio :
    Filter.Tendsto approachRatio Filter.atTop (𝓝 0) := by
  unfold approachRatio
  simpa only [mul_zero] using
    (tendsto_const_nhds.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 0)))
private noncomputable def approachPoint
    (v w : T.Vertex) (f : T.Triangle) (hvf : v ∈ f.1) (hwf : w ∈ f.1)
    (n : ℕ) : T.realization :=
  ⟨AffineMap.lineMap (k := ℝ)
      (Pi.single v (1 : ℝ) : T.Vertex → ℝ)
      (Pi.single w (1 : ℝ) : T.Vertex → ℝ) (approachRatio n), by
    have hr : approachRatio n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(approachRatio_pos n).le, (approachRatio_lt_one n).le⟩
    have hstd :
        AffineMap.lineMap (k := ℝ)
          (Pi.single v (1 : ℝ) : T.Vertex → ℝ)
          (Pi.single w (1 : ℝ) : T.Vertex → ℝ) (approachRatio n) ∈
          stdSimplex ℝ T.Vertex :=
      (convex_stdSimplex ℝ T.Vertex).lineMap_mem
        (single_mem_stdSimplex ℝ v) (single_mem_stdSimplex ℝ w) hr
    refine ⟨hstd, f.1, f.2, ?_⟩
    intro u hu
    have huv : u ≠ v := fun h ↦ hu (h ▸ hvf)
    have huw : u ≠ w := fun h ↦ hu (h ▸ hwf)
    simp [AffineMap.lineMap_apply, huv, huw]⟩
private theorem tendsto_approachPoint
    (v w : T.Vertex) (f : T.Triangle) (hvf : v ∈ f.1) (hwf : w ∈ f.1) :
    Filter.Tendsto (T.approachPoint v w f hvf hwf)
      Filter.atTop (𝓝 (T.realizationVertex v f hvf)) := by
  rw [tendsto_subtype_rng]
  change Filter.Tendsto
    (fun n ↦
      AffineMap.lineMap (k := ℝ)
        (Pi.single v (1 : ℝ) : T.Vertex → ℝ)
        (Pi.single w (1 : ℝ) : T.Vertex → ℝ) (approachRatio n))
    Filter.atTop (𝓝 (Pi.single v 1))
  have hcontinuous :
      Continuous
        (AffineMap.lineMap (k := ℝ)
          (Pi.single v (1 : ℝ) : T.Vertex → ℝ)
          (Pi.single w (1 : ℝ) : T.Vertex → ℝ)) :=
    AffineMap.lineMap_continuous
  simpa [Function.comp_def] using
    hcontinuous.continuousAt.tendsto.comp tendsto_approachRatio
private theorem approachPoint_mem_faceCarrier
    (v w : T.Vertex) (f : T.Triangle) (hvf : v ∈ f.1) (hwf : w ∈ f.1)
    (n : ℕ) :
    T.approachPoint v w f hvf hwf n ∈ T.toIntrinsic.faceCarrier f.1 := by
  intro u hu
  have huv : u ≠ v := fun h ↦ hu (h ▸ hvf)
  have huw : u ≠ w := fun h ↦ hu (h ▸ hwf)
  simp [approachPoint, AffineMap.lineMap_apply, huv, huw]
private theorem approachPoint_ne_vertex
    (v w : T.Vertex) (f : T.Triangle) (hvf : v ∈ f.1) (hwf : w ∈ f.1)
    (hvw : v ≠ w) (n : ℕ) :
    T.approachPoint v w f hvf hwf n ≠ T.realizationVertex v f hvf := by
  intro h
  have hcoord := congrArg (fun x : T.realization ↦ x.1 w) h
  have hwv : w ≠ v := Ne.symm hvw
  simp [approachPoint, AffineMap.lineMap_apply, realizationVertex, hwv,
    approachRatio_pos n |>.ne'] at hcoord
private theorem approachPoint_mem_openStar
    (v w : T.Vertex) (f : T.Triangle) (hvf : v ∈ f.1) (hwf : w ∈ f.1)
    (hvw : v ≠ w) (n : ℕ) :
    0 < (T.approachPoint v w f hvf hwf n).1 v := by
  have hwv : w ≠ v := Ne.symm hvw
  simp only [approachPoint, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, ne_eq, hwv, not_false_eq_true, Pi.single_eq_of_ne',
    Pi.single_eq_same, zero_sub, smul_eq_mul, mul_neg, mul_one, lt_neg_add_iff_add_lt, add_zero,
    gt_iff_lt]
  exact approachRatio_lt_one n
private theorem exists_other_vertex
    (v : T.Vertex) (f : T.Triangle) (_hvf : v ∈ f.1) :
    ∃ w ∈ f.1, v ≠ w := by
  have hcard : 1 < f.1.card := by
    rw [T.triangle_card f]
    decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  by_cases hav : a = v
  · exact ⟨b, hb, fun hvb ↦ hab (hav.trans hvb)⟩
  · exact ⟨a, ha, Ne.symm hav⟩
private theorem card_inter_le_one_of_not_reachable
    (v : T.Vertex) (root q r : T.Triangle)
    (hvq : v ∈ q.1) (hvr : v ∈ r.1)
    (hq :
      Relation.ReflTransGen
        (TriangleFamily.FaceAdjacentAtVertex T.faces v) root q)
    (hr :
      ¬ Relation.ReflTransGen
        (TriangleFamily.FaceAdjacentAtVertex T.faces v) root r) :
    (q.1 ∩ r.1).card ≤ 1 := by
  by_contra hcard
  have hlt : 1 < (q.1 ∩ r.1).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  let w := if a = v then b else a
  have hwinter : w ∈ q.1 ∩ r.1 := by
    dsimp [w]
    split
    · exact hb
    · exact ha
  have hvw : v ≠ w := by
    dsimp [w]
    split
    next h =>
      intro hvb
      exact hab (h.trans hvb)
    next h => exact Ne.symm h
  have hadj :
      TriangleFamily.FaceAdjacentAtVertex T.faces v q r := by
    refine ⟨{v, w}, by simp [hvw], by simp, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hvq
      · exact (Finset.mem_inter.mp hwinter).1
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hvr
      · exact (Finset.mem_inter.mp hwinter).2
  exact hr (hq.tail hadj)
private theorem vertexPoint_eq_realizationVertex_of_positive
    (v : T.Vertex) (f : T.Triangle) (hvf : v ∈ f.1)
    (u : T.toIntrinsic.UsedVertex)
    (hpos : 0 < (T.toIntrinsic.vertexPoint u).1 v) :
    T.toIntrinsic.vertexPoint u = T.realizationVertex v f hvf := by
  have huv : u.1 = v := by
    by_contra hne
    have : (T.toIntrinsic.vertexPoint u).1 v = 0 := by
      simp [Moise.IntrinsicTwoComplex.vertexPoint, hne]
    linarith
  apply Subtype.ext
  simp [Moise.IntrinsicTwoComplex.vertexPoint, realizationVertex, huv]
theorem faces_isStrongVertexStarConnected
    [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] :
    let _ := (inferInstance : IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S)
    TriangleFamily.IsStrongVertexStarConnected T.faces := by
  dsimp
  classical
  intro v f g hvf hvg
  let Adj :=
    TriangleFamily.FaceAdjacentAtVertex T.faces v
  by_cases hfg : Relation.ReflTransGen Adj f g
  · exact hfg
  let pR : T.realization := T.realizationVertex v f hvf
  let U : TopologicalSpace.Opens S :=
    ⟨{x | 0 < (T.homeo.symm x).1 v}, by
      exact isOpen_lt continuous_const
        ((continuous_apply v).comp
          (continuous_subtype_val.comp T.homeo.symm.continuous))⟩
  let p : U := ⟨T.homeo pR, by
    change 0 < (T.homeo.symm (T.homeo pR)).1 v
    simp [pR, realizationVertex]⟩
  obtain ⟨c, _hcfaithful, hcore⟩ :=
    Moise.exists_moiseChart_core_mem_nhds U p
  have hpDomain : p ∈ c.domain :=
    c.core_subset_domain (mem_of_mem_nhds hcore)
  let W : Set U := c.domain \ {p}
  have hWpath : IsPathConnected W := by
    exact c.isPathConnected_domain_diff_finite {p} (Set.finite_singleton p)
  let Reach : T.Triangle → Prop :=
    fun q ↦ Relation.ReflTransGen Adj f q
  let C : T.Triangle → Set U :=
    fun q ↦ {z | T.homeo.symm z.1 ∈ T.toIntrinsic.faceCarrier q.1}
  have hCclosed (q : T.Triangle) : IsClosed (C q) := by
    exact (T.toIntrinsic.faceCarrier_closed q.1).preimage
      (T.homeo.symm.continuous.comp continuous_subtype_val)
  let A : Set U := ⋃ q ∈ {q | Reach q}, C q
  let B : Set U := ⋃ q ∈ {q | ¬ Reach q}, C q
  have hAclosed : IsClosed A := by
    exact Set.toFinite {q | Reach q} |>.isClosed_biUnion
      (fun q _ ↦ hCclosed q)
  have hBclosed : IsClosed B := by
    exact Set.toFinite {q | ¬ Reach q} |>.isClosed_biUnion
      (fun q _ ↦ hCclosed q)
  have hWcover : W ⊆ A ∪ B := by
    intro z hz
    let x : T.realization := T.homeo.symm z.1
    rcases x.2.2 with ⟨q, hq, hxq⟩
    let q' : T.Triangle := ⟨q, hq⟩
    by_cases hreach : Reach q'
    · left
      exact Set.mem_iUnion₂_of_mem hreach hxq
    · right
      exact Set.mem_iUnion₂_of_mem hreach hxq
  have hWdisjoint : ∀ z ∈ W, ¬ (z ∈ A ∧ z ∈ B) := by
    intro z hzW hzAB
    rcases hzAB with ⟨hzA, hzB⟩
    simp only [A, B, Set.mem_iUnion, exists_prop] at hzA hzB
    obtain ⟨q, hqReach, hzq⟩ := hzA
    obtain ⟨r, hrReach, hzr⟩ := hzB
    have hzpos : 0 < (T.homeo.symm z.1).1 v := z.2
    have hvq : v ∈ q.1 := by
      by_contra hv
      have hzzero := hzq v hv
      linarith
    have hvr : v ∈ r.1 := by
      by_contra hv
      have hzzero := hzr v hv
      linarith
    have hcard : (q.1 ∩ r.1).card ≤ 1 :=
      T.card_inter_le_one_of_not_reachable v f q r hvq hvr hqReach hrReach
    have hzinter :
        T.homeo.symm z.1 ∈ T.toIntrinsic.faceCarrier (q.1 ∩ r.1) := by
      rw [← T.toIntrinsic.faceCarrier_inter]
      exact ⟨hzq, hzr⟩
    obtain ⟨u, hu⟩ :=
      T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
        q Finset.inter_subset_left hcard hzinter
    have huPos : 0 < (T.toIntrinsic.vertexPoint u).1 v := by
      rw [← hu]
      exact hzpos
    have hup :
        T.toIntrinsic.vertexPoint u = T.realizationVertex v f hvf :=
      T.vertexPoint_eq_realizationVertex_of_positive v f hvf u huPos
    have hzR : T.homeo.symm z.1 = pR := by
      exact hu.trans hup
    have hzp : z = p := by
      apply Subtype.ext
      apply T.homeo.symm.injective
      simpa [p] using hzR
    exact hzW.2 (by simp [hzp])
  have exists_face_point (q : T.Triangle) (hvq : v ∈ q.1) :
      ∃ z : U, z ∈ W ∧ z ∈ C q := by
    obtain ⟨w, hwq, hvw⟩ := T.exists_other_vertex v q hvq
    let zseq : ℕ → U := fun n ↦
      ⟨T.homeo (T.approachPoint v w q hvq hwq n), by
        change 0 <
          (T.homeo.symm (T.homeo (T.approachPoint v w q hvq hwq n))).1 v
        simpa using T.approachPoint_mem_openStar v w q hvq hwq hvw n⟩
    have hzseq : Filter.Tendsto zseq Filter.atTop (𝓝 p) := by
      rw [tendsto_subtype_rng]
      have h :=
        T.homeo.continuous.continuousAt.tendsto.comp
          (T.tendsto_approachPoint v w q hvq hwq)
      have h' :
          Filter.Tendsto
            (fun n ↦ T.homeo (T.approachPoint v w q hvq hwq n))
            Filter.atTop
            (𝓝 (T.homeo (T.realizationVertex v q hvq))) := by
        simpa only [Function.comp_def] using h
      convert h' using 1
      simp [p, pR, realizationVertex]
    have heventually : ∀ᶠ n in Filter.atTop, zseq n ∈ c.domain :=
      hzseq (c.isOpen_domain.mem_nhds hpDomain)
    obtain ⟨n, hn⟩ := heventually.exists
    refine ⟨zseq n, ⟨hn, ?_⟩, ?_⟩
    · intro hnp
      have hval : (zseq n).1 = p.1 :=
        congrArg Subtype.val (Set.mem_singleton_iff.mp hnp)
      have hhomeo :
          T.homeo (T.approachPoint v w q hvq hwq n) =
            T.homeo (T.realizationVertex v q hvq) := by
        simpa [zseq, p, pR, realizationVertex] using hval
      exact T.approachPoint_ne_vertex v w q hvq hwq hvw n
        (T.homeo.injective hhomeo)
    · change T.homeo.symm (zseq n).1 ∈ T.toIntrinsic.faceCarrier q.1
      simpa [zseq] using T.approachPoint_mem_faceCarrier v w q hvq hwq n
  obtain ⟨za, hzaW, hzaC⟩ := exists_face_point f hvf
  obtain ⟨zb, hzbW, hzbC⟩ := exists_face_point g hvg
  have hfReach : Reach f := Relation.ReflTransGen.refl
  have hzaA : za ∈ A := Set.mem_iUnion₂_of_mem hfReach hzaC
  have hzgNotReach : ¬ Reach g := hfg
  have hzbB : zb ∈ B := Set.mem_iUnion₂_of_mem hzgNotReach hzbC
  have hzaNotB : za ∉ B :=
    fun hzaB ↦ hWdisjoint za hzaW ⟨hzaA, hzaB⟩
  have hzbNotA : zb ∉ A :=
    fun hzbA ↦ hWdisjoint zb hzbW ⟨hzbA, hzbB⟩
  have hsepCover : W ⊆ Aᶜ ∪ Bᶜ := by
    intro z hzW
    by_cases hzA : z ∈ A
    · exact Or.inr (fun hzB ↦ hWdisjoint z hzW ⟨hzA, hzB⟩)
    · exact Or.inl hzA
  have hleft : (W ∩ Aᶜ).Nonempty := ⟨zb, hzbW, hzbNotA⟩
  have hright : (W ∩ Bᶜ).Nonempty := ⟨za, hzaW, hzaNotB⟩
  obtain ⟨z, hzW, hzA, hzB⟩ :=
    hWpath.isConnected.isPreconnected Aᶜ Bᶜ
      hAclosed.isOpen_compl hBclosed.isOpen_compl
      hsepCover hleft hright
  rcases hWcover hzW with hzA' | hzB'
  · exact (hzA hzA').elim
  · exact (hzB hzB').elim
end GeometricTriangulation
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.PolygonCellRadial -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex
namespace Circle
noncomputable def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩
@[simp]
theorem coe_direction (z : ℂ) (hz : z ≠ 0) :
    (direction z hz : ℂ) = z / ‖z‖ :=
  rfl
theorem continuous_direction :
    Continuous (fun w : {w : ℂ // w ≠ 0} =>
      direction (w : ℂ) w.property) := by
  apply continuous_induced_rng.2
  change Continuous (fun w : {w : ℂ // w ≠ 0} =>
    (w : ℂ) / ‖(w : ℂ)‖)
  have hnorm : Continuous (fun w : {w : ℂ // w ≠ 0} =>
      (‖(w : ℂ)‖ : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val.norm
  exact continuous_subtype_val.div₀ hnorm fun w =>
    ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property)
noncomputable def radialMap (h : Circle ≃ₜ Circle) (z : ℂ) : ℂ :=
  if hz : z = 0 then 0
  else (‖z‖ : ℂ) * (h (direction z hz) : ℂ)
@[simp]
theorem radialMap_zero (h : Circle ≃ₜ Circle) :
    radialMap h 0 = 0 := by
  simp [radialMap]
theorem radialMap_of_ne (h : Circle ≃ₜ Circle) {z : ℂ} (hz : z ≠ 0) :
    radialMap h z = (‖z‖ : ℂ) * (h (direction z hz) : ℂ) := by
  simp [radialMap, hz]
@[simp]
theorem norm_radialMap (h : Circle ≃ₜ Circle) (z : ℂ) :
    ‖radialMap h z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    simp
  · rw [radialMap_of_ne h hz, norm_mul, Circle.norm_coe]
    simp
theorem radialMap_ne_zero (h : Circle ≃ₜ Circle) {z : ℂ} (hz : z ≠ 0) :
    radialMap h z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_radialMap]
  exact norm_ne_zero_iff.mpr hz
theorem direction_radialMap (h : Circle ≃ₜ Circle) {z : ℂ} (hz : z ≠ 0) :
    direction (radialMap h z) (radialMap_ne_zero h hz) =
      h (direction z hz) := by
  apply Subtype.ext
  rw [coe_direction, radialMap_of_ne h hz]
  simp only [norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_eq_abs, abs_norm]
  field_simp [norm_ne_zero_iff.mpr hz]
theorem radialMap_symm_apply (h : Circle ≃ₜ Circle) (z : ℂ) :
    radialMap h.symm (radialMap h z) = z := by
  by_cases hz : z = 0
  · subst z
    simp
  · rw [radialMap_of_ne h.symm (radialMap_ne_zero h hz),
      direction_radialMap h hz, h.symm_apply_apply, norm_radialMap,
      coe_direction]
    field_simp [norm_ne_zero_iff.mpr hz]
theorem continuousAt_radialMap_zero (h : Circle ≃ₜ Circle) :
    ContinuousAt (radialMap h) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro z hz
  rw [radialMap_zero, dist_zero_right, norm_radialMap,
    ← dist_zero_right]
  exact hz
theorem continuousAt_radialMap_of_ne (h : Circle ≃ₜ Circle)
    {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (radialMap h) z := by
  have hrestrict :
      Continuous (fun w : {w : ℂ // w ≠ 0} => radialMap h w) := by
    have heq :
        (fun w : {w : ℂ // w ≠ 0} => radialMap h w) =
          fun w : {w : ℂ // w ≠ 0} => (‖(w : ℂ)‖ : ℂ) *
            (h (direction (w : ℂ) w.property) : ℂ) := by
      funext w
      exact radialMap_of_ne h w.property
    rw [heq]
    have hnorm : Continuous (fun w : {w : ℂ // w ≠ 0} =>
        (‖(w : ℂ)‖ : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_subtype_val.norm
    exact hnorm.mul
      (continuous_subtype_val.comp
        (h.continuous.comp continuous_direction))
  have hOn : ContinuousOn (radialMap h) ({0}ᶜ : Set ℂ) := by
    rw [continuousOn_iff_continuous_restrict]
    exact hrestrict
  exact (hOn z hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)
theorem continuous_radialMap (h : Circle ≃ₜ Circle) :
    Continuous (radialMap h) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact continuousAt_radialMap_zero h
  · exact continuousAt_radialMap_of_ne h hz
@[simp]
theorem radialMap_coe (h : Circle ≃ₜ Circle) (z : Circle) :
    radialMap h (z : ℂ) = (h z : ℂ) := by
  rw [radialMap_of_ne h z.coe_ne_zero, z.norm_coe]
  have hdirection : direction (z : ℂ) z.coe_ne_zero = z := by
    apply Circle.ext
    rw [coe_direction, z.norm_coe]
    simp
  rw [hdirection]
  simp
end Circle
namespace PolygonCell
noncomputable def radialHomeomorph {n m : ℕ} (h : Circle ≃ₜ Circle) :
    PolygonCell n ≃ₜ PolygonCell m where
  toFun z := ⟨Circle.radialMap h z.val, by
    rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_radialMap]
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property⟩
  invFun z := ⟨Circle.radialMap h.symm z.val, by
    rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_radialMap]
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property⟩
  left_inv := by
    intro z
    apply PolygonCell.ext
    exact Circle.radialMap_symm_apply h z.val
  right_inv := by
    intro z
    apply PolygonCell.ext
    exact Circle.radialMap_symm_apply h.symm z.val
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact Circle.continuous_radialMap h |>.comp PolygonCell.continuous_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact Circle.continuous_radialMap h.symm |>.comp PolygonCell.continuous_val
@[simp]
theorem radialHomeomorph_apply_val {n m : ℕ} (h : Circle ≃ₜ Circle)
    (z : PolygonCell n) :
    (radialHomeomorph (n := n) (m := m) h z).val =
      Circle.radialMap h z.val :=
  rfl
@[simp]
theorem radialHomeomorph_ofCircle {n m : ℕ} (h : Circle ≃ₜ Circle)
    (z : Circle) :
    radialHomeomorph h (ofCircle n z) = ofCircle m (h z) := by
  apply PolygonCell.ext
  exact Circle.radialMap_coe h z
end PolygonCell
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.TriangleCell -/
section
open Set Topology
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open Moise
namespace TriangleCell
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
abbrev StandardTriangle :=
  Moise.standardTrianglePlaneComplex.support
abbrev StandardTriangleBoundary :=
  frontier Moise.standardTrianglePlaneComplex.support
noncomputable def boundaryParam (x : ℝ) : Moise.Plane :=
  if x ≤ 1 then
    AffineMap.lineMap (k := ℝ)
      (Moise.standardTriangleVertex 0) (Moise.standardTriangleVertex 1) x
  else if x ≤ 2 then
    AffineMap.lineMap (k := ℝ)
      (Moise.standardTriangleVertex 1) (Moise.standardTriangleVertex 2) (x - 1)
  else
    AffineMap.lineMap (k := ℝ)
      (Moise.standardTriangleVertex 2) (Moise.standardTriangleVertex 0) (x - 2)
theorem continuous_boundaryParam : Continuous boundaryParam := by
  unfold boundaryParam
  apply Continuous.if_le
    (by fun_prop)
    (by
      apply Continuous.if_le (by fun_prop) (by fun_prop)
        continuous_id continuous_const
      intro x hx
      change x = 2 at hx
      subst x
      norm_num [AffineMap.lineMap_apply_module])
    continuous_id continuous_const
  intro x hx
  change x = 1 at hx
  subst x
  norm_num [AffineMap.lineMap_apply_module]
@[simp]
theorem boundaryParam_zero :
    boundaryParam 0 = Moise.standardTriangleVertex 0 := by
  simp [boundaryParam]
@[simp]
theorem boundaryParam_one :
    boundaryParam 1 = Moise.standardTriangleVertex 1 := by
  simp [boundaryParam]
@[simp]
theorem boundaryParam_two :
    boundaryParam 2 = Moise.standardTriangleVertex 2 := by
  norm_num [boundaryParam]
@[simp]
theorem boundaryParam_three :
    boundaryParam 3 = Moise.standardTriangleVertex 0 := by
  norm_num [boundaryParam]
theorem boundaryParam_mem_frontier {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 3) :
    boundaryParam x ∈ StandardTriangleBoundary := by
  change boundaryParam x ∈
    frontier Moise.standardTrianglePlaneComplex.support
  rw [Moise.standardTrianglePlaneComplex_support,
    ← Moise.standardTriangleCircle_carrier]
  by_cases hx1 : x ≤ 1
  · apply Set.mem_iUnion.mpr
    refine ⟨(0 : ZMod 3), ?_⟩
    change _ ∈ segment ℝ _ _
    rw [segment_eq_image_lineMap]
    refine ⟨x, ⟨hx.1, hx1⟩, ?_⟩
    change
      AffineMap.lineMap (k := ℝ)
          (Moise.standardTriangleVertex 0)
          (Moise.standardTriangleVertex 1) x =
        boundaryParam x
    rw [boundaryParam, if_pos hx1]
  · have hx1' : 1 < x := lt_of_not_ge hx1
    by_cases hx2 : x ≤ 2
    · apply Set.mem_iUnion.mpr
      refine ⟨(1 : ZMod 3), ?_⟩
      change _ ∈ segment ℝ _ _
      rw [segment_eq_image_lineMap]
      refine ⟨x - 1, ⟨by linarith, by linarith⟩, ?_⟩
      change
        AffineMap.lineMap (k := ℝ)
            (Moise.standardTriangleVertex 1)
            (Moise.standardTriangleVertex 2) (x - 1) =
          boundaryParam x
      rw [boundaryParam, if_neg hx1, if_pos hx2]
    · have hx2' : 2 < x := lt_of_not_ge hx2
      apply Set.mem_iUnion.mpr
      refine ⟨(2 : ZMod 3), ?_⟩
      change _ ∈ segment ℝ _ _
      rw [segment_eq_image_lineMap]
      refine ⟨x - 2, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
      change
        AffineMap.lineMap (k := ℝ)
            (Moise.standardTriangleVertex 2)
            (Moise.standardTriangleVertex 0) (x - 2) =
          boundaryParam x
      rw [boundaryParam, if_neg hx1, if_neg hx2]
noncomputable def boundaryParamIcc (x : Set.Icc (0 : ℝ) (0 + 3)) :
    StandardTriangleBoundary :=
  ⟨boundaryParam x, boundaryParam_mem_frontier (by simpa only [zero_add] using x.2)⟩
theorem continuous_boundaryParamIcc : Continuous boundaryParamIcc := by
  apply Continuous.subtype_mk
  exact continuous_boundaryParam.comp continuous_subtype_val
theorem boundaryParamIcc_zero_eq_three :
    boundaryParamIcc ⟨0, by norm_num⟩ =
      boundaryParamIcc ⟨3, by norm_num⟩ := by
  apply Subtype.ext
  exact boundaryParam_zero.trans boundaryParam_three.symm
private theorem boundaryParam_eq_iff
    (x y : Set.Icc (0 : ℝ) (0 + 3))
    (h : boundaryParam x = boundaryParam y) :
    x = y ∨
      (x = ⟨0, by norm_num⟩ ∧ y = ⟨3, by norm_num⟩) ∨
      (x = ⟨3, by norm_num⟩ ∧ y = ⟨0, by norm_num⟩) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx3 : (x : ℝ) ≤ 3 := by simpa only [zero_add] using x.2.2
  have hy0 : 0 ≤ (y : ℝ) := y.2.1
  have hy3 : (y : ℝ) ≤ 3 := by simpa only [zero_add] using y.2.2
  have h0 := congrArg (fun p : Moise.Plane => p 0) h
  have h1 := congrArg (fun p : Moise.Plane => p 1) h
  by_cases hx1 : (x : ℝ) ≤ 1
  · by_cases hy1 : (y : ℝ) ≤ 1
    · left
      apply Subtype.ext
      simp only [Fin.isValue, boundaryParam, hx1, ↓reduceIte, Moise.standardTriangleVertex,
        Matrix.cons_val_zero, Matrix.cons_val_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero, mul_one, zero_add,
        hy1] at h0
      exact h0
    · have hy1' : 1 < (y : ℝ) := lt_of_not_ge hy1
      by_cases hy2 : (y : ℝ) ≤ 2
      · simp [boundaryParam, hx1, hy1, hy2, Moise.standardTriangleVertex,
          AffineMap.lineMap_apply_module] at h0 h1
        exfalso
        linarith
      · right
        left
        have hy2' : 2 < (y : ℝ) := lt_of_not_ge hy2
        simp [boundaryParam, hx1, hy1, hy2, Moise.standardTriangleVertex,
          AffineMap.lineMap_apply_module] at h0 h1
        constructor <;> apply Subtype.ext <;> simp_all ; linarith
  · have hx1' : 1 < (x : ℝ) := lt_of_not_ge hx1
    by_cases hx2 : (x : ℝ) ≤ 2
    · by_cases hy1 : (y : ℝ) ≤ 1
      · simp [boundaryParam, hx1, hx2, hy1, Moise.standardTriangleVertex,
          AffineMap.lineMap_apply_module] at h0 h1
        exfalso
        linarith
      · have hy1' : 1 < (y : ℝ) := lt_of_not_ge hy1
        by_cases hy2 : (y : ℝ) ≤ 2
        · left
          apply Subtype.ext
          simp [boundaryParam, hx1, hx2, hy1, hy2,
            Moise.standardTriangleVertex,
            AffineMap.lineMap_apply_module] at h0 h1
          linarith
        · have hy2' : 2 < (y : ℝ) := lt_of_not_ge hy2
          simp [boundaryParam, hx1, hx2, hy1, hy2,
            Moise.standardTriangleVertex,
            AffineMap.lineMap_apply_module] at h0 h1
          exfalso
          linarith
    · have hx2' : 2 < (x : ℝ) := lt_of_not_ge hx2
      by_cases hy1 : (y : ℝ) ≤ 1
      · right
        right
        simp [boundaryParam, hx1, hx2, hy1, Moise.standardTriangleVertex,
          AffineMap.lineMap_apply_module] at h0 h1
        constructor <;> apply Subtype.ext <;> simp_all ; linarith
      · have hy1' : 1 < (y : ℝ) := lt_of_not_ge hy1
        by_cases hy2 : (y : ℝ) ≤ 2
        · simp [boundaryParam, hx1, hx2, hy1, hy2,
            Moise.standardTriangleVertex,
            AffineMap.lineMap_apply_module] at h0 h1
          exfalso
          linarith
        · left
          apply Subtype.ext
          simp [boundaryParam, hx1, hx2, hy1, hy2,
            Moise.standardTriangleVertex,
            AffineMap.lineMap_apply_module] at h0 h1
          linarith
noncomputable def boundaryQuotMap :
    Quot (AddCircle.EndpointIdent (3 : ℝ) 0) → StandardTriangleBoundary :=
  Quot.lift boundaryParamIcc (by
    rintro _ _ ⟨_⟩
    simpa only [zero_add] using boundaryParamIcc_zero_eq_three)
theorem continuous_boundaryQuotMap : Continuous boundaryQuotMap := by
  exact continuous_quot_lift _ continuous_boundaryParamIcc
theorem injective_boundaryQuotMap : Function.Injective boundaryQuotMap := by
  intro q r
  induction q using Quot.inductionOn with
  | _ x =>
      induction r using Quot.inductionOn with
      | _ y =>
          intro h
          change boundaryParamIcc x = boundaryParamIcc y at h
          have hval : boundaryParam x = boundaryParam y :=
            congrArg Subtype.val h
          rcases boundaryParam_eq_iff x y hval with hxy | hends | hends
          · subst y
            rfl
          · rcases hends with ⟨rfl, rfl⟩
            have hend :
                AddCircle.EndpointIdent (3 : ℝ) 0
                  ⟨0, by norm_num⟩ ⟨0 + 3, by norm_num⟩ :=
              AddCircle.EndpointIdent.mk
            simpa only [zero_add] using Quot.sound hend
          · rcases hends with ⟨rfl, rfl⟩
            have hend :
                AddCircle.EndpointIdent (3 : ℝ) 0
                  ⟨0, by norm_num⟩ ⟨0 + 3, by norm_num⟩ :=
              AddCircle.EndpointIdent.mk
            simpa only [zero_add] using (Quot.sound hend).symm
theorem surjective_boundaryQuotMap : Function.Surjective boundaryQuotMap := by
  intro p
  have hpCarrier : p.1 ∈ Moise.standardTriangleCircle.carrier := by
    rw [Moise.standardTriangleCircle_carrier,
      ← Moise.standardTrianglePlaneComplex_support]
    exact p.2
  change p.1 ∈
    ⋃ i : ZMod 3, Moise.standardTriangleCircle.edgeSegment i at hpCarrier
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpCarrier
  fin_cases i
  · change p.1 ∈ segment ℝ
      (Moise.standardTriangleVertex 0) (Moise.standardTriangleVertex 1) at hi
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, htp⟩ := hi
    let x : Set.Icc (0 : ℝ) (0 + 3) :=
      ⟨t, ht.1, by norm_num; linarith [ht.2]⟩
    refine ⟨Quot.mk _ x, ?_⟩
    change boundaryParamIcc x = p
    apply Subtype.ext
    change boundaryParam t = p.1
    rw [boundaryParam, if_pos ht.2]
    exact htp
  · change p.1 ∈ segment ℝ
      (Moise.standardTriangleVertex 1) (Moise.standardTriangleVertex 2) at hi
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, htp⟩ := hi
    let x : Set.Icc (0 : ℝ) (0 + 3) :=
      ⟨1 + t, by linarith [ht.1], by norm_num; linarith [ht.2]⟩
    refine ⟨Quot.mk _ x, ?_⟩
    change boundaryParamIcc x = p
    apply Subtype.ext
    change boundaryParam (1 + t) = p.1
    by_cases ht0 : t = 0
    · subst t
      simpa [Moise.standardTriangleVertex] using htp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rw [boundaryParam, if_neg (by linarith), if_pos (by linarith [ht.2])]
      convert htp using 1; ring
  · change p.1 ∈ segment ℝ
      (Moise.standardTriangleVertex 2) (Moise.standardTriangleVertex 0) at hi
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, htp⟩ := hi
    let x : Set.Icc (0 : ℝ) (0 + 3) :=
      ⟨2 + t, by linarith [ht.1], by norm_num; linarith [ht.2]⟩
    refine ⟨Quot.mk _ x, ?_⟩
    change boundaryParamIcc x = p
    apply Subtype.ext
    change boundaryParam (2 + t) = p.1
    by_cases ht0 : t = 0
    · subst t
      simpa [Moise.standardTriangleVertex] using htp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rw [boundaryParam, if_neg (by linarith), if_neg (by linarith)]
      convert htp using 1; ring
noncomputable def addCircleBoundaryHomeomorph :
    AddCircle (3 : ℝ) ≃ₜ StandardTriangleBoundary :=
  let e : AddCircle (3 : ℝ) ≃ StandardTriangleBoundary :=
    (AddCircle.equivIccQuot 3 0).trans
      (Equiv.ofBijective boundaryQuotMap
        ⟨injective_boundaryQuotMap, surjective_boundaryQuotMap⟩)
  Continuous.homeoOfEquivCompactToT2 (f := e) (by
    exact continuous_boundaryQuotMap.comp
      (AddCircle.homeoIccQuot 3 0).continuous)
noncomputable def circleBoundaryHomeomorph :
    Circle ≃ₜ StandardTriangleBoundary :=
  (AddCircle.homeomorphCircle (by norm_num : (3 : ℝ) ≠ 0)).symm.trans
    addCircleBoundaryHomeomorph
private theorem addCircleBoundaryHomeomorph_coe_Icc
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 3) :
    addCircleBoundaryHomeomorph (x : AddCircle (3 : ℝ)) =
      boundaryParamIcc
        ⟨x, by simpa only [zero_add] using hx⟩ := by
  by_cases hx3 : x = 3
  · subst x
    rw [show (↑(3 : ℝ) : AddCircle (3 : ℝ)) = 0 by
      exact AddCircle.coe_period (3 : ℝ)]
    have hzero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 3 := by norm_num
    have hzero' : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 3) := by
      simpa only [zero_add] using hzero
    change
      boundaryQuotMap
          (AddCircle.equivIccQuot 3 0 (0 : AddCircle (3 : ℝ))) =
        boundaryParamIcc ⟨3, by norm_num⟩
    have he :=
      (AddCircle.equivIco (3 : ℝ) 0).apply_symm_apply ⟨0, hzero'⟩
    change AddCircle.equivIco (3 : ℝ) 0 (0 : AddCircle (3 : ℝ)) =
      ⟨0, hzero'⟩ at he
    rw [show AddCircle.equivIccQuot 3 0 (0 : AddCircle (3 : ℝ)) =
        Quot.mk _ ⟨0, by norm_num⟩ by
      change Quot.mk _ (Set.inclusion Set.Ico_subset_Icc_self
        (AddCircle.equivIco 3 0 (0 : AddCircle (3 : ℝ)))) = _
      rw [he]]
    exact boundaryParamIcc_zero_eq_three
  · have hxIco : x ∈ Set.Ico (0 : ℝ) 3 :=
      ⟨hx.1, hx.2.lt_of_ne hx3⟩
    have hxIco' : x ∈ Set.Ico (0 : ℝ) (0 + 3) := by
      simpa only [zero_add] using hxIco
    change
      boundaryQuotMap
          (AddCircle.equivIccQuot 3 0 (x : AddCircle (3 : ℝ))) =
        boundaryParamIcc ⟨x, by simpa only [zero_add] using hx⟩
    have he :=
      (AddCircle.equivIco (3 : ℝ) 0).apply_symm_apply ⟨x, hxIco'⟩
    change AddCircle.equivIco (3 : ℝ) 0 (x : AddCircle (3 : ℝ)) =
      ⟨x, hxIco'⟩ at he
    rw [show AddCircle.equivIccQuot 3 0 (x : AddCircle (3 : ℝ)) =
        Quot.mk _ ⟨x, by simpa only [zero_add] using hx⟩ by
      change Quot.mk _ (Set.inclusion Set.Ico_subset_Icc_self
        (AddCircle.equivIco 3 0 (x : AddCircle (3 : ℝ)))) = _
      rw [he]]
    rfl
theorem circleBoundaryHomeomorph_side
    (i : Fin 3) (t : unitInterval) :
    circleBoundaryHomeomorph
        (Circle.exp (PolygonCell.sideAngle i t)) =
      ⟨AffineMap.lineMap (k := ℝ)
          (Moise.standardTriangleVertex i)
          (Moise.standardTriangleVertex (finRotate 3 i)) t,
        by
          change
            AffineMap.lineMap (k := ℝ)
                (Moise.standardTriangleVertex i)
                (Moise.standardTriangleVertex (finRotate 3 i)) t ∈
              frontier Moise.standardTrianglePlaneComplex.support
          rw [Moise.standardTrianglePlaneComplex_support,
            ← Moise.standardTriangleCircle_carrier]
          apply Set.mem_iUnion.mpr
          refine ⟨(i : ZMod 3), ?_⟩
          change _ ∈ segment ℝ _ _
          rw [segment_eq_image_lineMap]
          refine ⟨t, t.2, ?_⟩
          congr 2; fin_cases i <;> rfl⟩ := by
  let x : ℝ := i + t
  have hx : x ∈ Set.Icc (0 : ℝ) 3 := by
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := by positivity
    have hi2 : (i : ℕ) ≤ 2 := Nat.le_of_lt_succ i.isLt
    have hi2' : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hi2
    constructor
    · dsimp [x]
      exact add_nonneg hi0 t.2.1
    · dsimp [x]
      linarith [t.2.2]
  have hcircle :
      AddCircle.homeomorphCircle (by norm_num : (3 : ℝ) ≠ 0)
          (x : AddCircle (3 : ℝ)) =
        Circle.exp (PolygonCell.sideAngle i t) := by
    rw [AddCircle.homeomorphCircle_apply]
    change Circle.exp (2 * Real.pi / 3 * x) =
      Circle.exp (PolygonCell.sideAngle i t)
    congr 1
    dsimp [x]
    unfold PolygonCell.sideAngle
    push_cast
    ring
  change
    addCircleBoundaryHomeomorph
        ((AddCircle.homeomorphCircle
          (by norm_num : (3 : ℝ) ≠ 0)).symm
            (Circle.exp (PolygonCell.sideAngle i t))) = _
  rw [← hcircle, Homeomorph.symm_apply_apply,
    addCircleBoundaryHomeomorph_coe_Icc hx]
  apply Subtype.ext
  change boundaryParam x =
    AffineMap.lineMap (k := ℝ)
      (Moise.standardTriangleVertex i)
      (Moise.standardTriangleVertex (finRotate 3 i)) t
  have hicases : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> simp
  rcases hicases with rfl | rfl | rfl
  · have hxval : x = (t : ℝ) := by simp [x]
    have hrot : finRotate 3 (0 : Fin 3) = 1 := rfl
    rw [hxval, hrot, boundaryParam, if_pos t.2.2]
  · have hxval : x = 1 + (t : ℝ) := by norm_num [x]
    have hrot : finRotate 3 (1 : Fin 3) = 2 := rfl
    rw [hxval, hrot]
    by_cases ht0 : (t : ℝ) = 0
    · have ht : t = 0 := Subtype.ext ht0
      subst t
      norm_num [boundaryParam, AffineMap.lineMap_apply_module]
    · have htpos : 0 < (t : ℝ) :=
        lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      rw [boundaryParam, if_neg (by linarith),
        if_pos (by linarith [t.2.2])]
      congr 2
      ring
  · have hxval : x = 2 + (t : ℝ) := by norm_num [x]
    have hrot : finRotate 3 (2 : Fin 3) = 0 := rfl
    rw [hxval, hrot]
    by_cases ht0 : (t : ℝ) = 0
    · have ht : t = 0 := Subtype.ext ht0
      subst t
      norm_num [boundaryParam, AffineMap.lineMap_apply_module]
    · have htpos : 0 < (t : ℝ) :=
        lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      rw [boundaryParam, if_neg (by linarith),
        if_neg (by linarith)]
      congr 2
      ring
theorem exists_triangleAmbientHomeomorph :
    ∃ h : Moise.Plane ≃ₜ ℂ,
      h '' Moise.standardTrianglePlaneComplex.support = Metric.closedBall 0 1 ∧
      h '' frontier Moise.standardTrianglePlaneComplex.support = Metric.sphere 0 1 := by
  obtain ⟨g, _hinterior, hclosure, hfrontier⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      Moise.standardTrianglePlaneComplex_isTriangle.convex
      Moise.standardTrianglePlaneComplex_isTriangle.infinite_interior.nonempty
      Moise.standardTrianglePlaneComplex.isCompact_support.isBounded
  let h : Moise.Plane ≃ₜ ℂ :=
    g.trans Moise.PolygonalCircle.planeComplexEquiv.toHomeomorph
  have hball :
      Moise.PolygonalCircle.planeComplexEquiv ''
          Metric.closedBall (0 : Moise.Plane) 1 =
        Metric.closedBall (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall,
        Moise.PolygonalCircle.norm_planeComplexEquiv] using hx
    · intro hz
      refine ⟨Moise.PolygonalCircle.planeComplexEquiv.symm z, ?_, by simp⟩
      simpa [Metric.mem_closedBall,
        Moise.PolygonalCircle.norm_planeComplexEquiv] using hz
  have hsphere :
      Moise.PolygonalCircle.planeComplexEquiv ''
          Metric.sphere (0 : Moise.Plane) 1 =
        Metric.sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_sphere,
        Moise.PolygonalCircle.norm_planeComplexEquiv] using hx
    · intro hz
      refine ⟨Moise.PolygonalCircle.planeComplexEquiv.symm z, ?_, by simp⟩
      simpa [Metric.mem_sphere,
        Moise.PolygonalCircle.norm_planeComplexEquiv] using hz
  refine ⟨h, ?_, ?_⟩
  · rw [show h '' Moise.standardTrianglePlaneComplex.support =
        Moise.PolygonalCircle.planeComplexEquiv ''
          (g '' Moise.standardTrianglePlaneComplex.support) by
      rw [Set.image_image]
      rfl]
    have hsupport :
        g '' Moise.standardTrianglePlaneComplex.support =
          Metric.closedBall (0 : Moise.Plane) 1 := by
      simpa only [
        Moise.standardTrianglePlaneComplex.isCompact_support.isClosed.closure_eq]
        using hclosure
    rw [hsupport, hball]
  · rw [show h '' frontier Moise.standardTrianglePlaneComplex.support =
        Moise.PolygonalCircle.planeComplexEquiv ''
          (g '' frontier Moise.standardTrianglePlaneComplex.support) by
      rw [Set.image_image]
      rfl]
    rw [hfrontier, hsphere]
noncomputable def triangleAmbientHomeomorph : Moise.Plane ≃ₜ ℂ :=
  Classical.choose exists_triangleAmbientHomeomorph
theorem triangleAmbientHomeomorph_image_triangle :
    triangleAmbientHomeomorph '' Moise.standardTrianglePlaneComplex.support =
      Metric.closedBall 0 1 :=
  (Classical.choose_spec exists_triangleAmbientHomeomorph).1
theorem triangleAmbientHomeomorph_image_boundary :
    triangleAmbientHomeomorph ''
        frontier Moise.standardTrianglePlaneComplex.support =
      Metric.sphere 0 1 :=
  (Classical.choose_spec exists_triangleAmbientHomeomorph).2
noncomputable def triangleDiskHomeomorph :
    StandardTriangle ≃ₜ PolygonCell 3 where
  toFun z :=
    ⟨triangleAmbientHomeomorph z.1, by
      rw [← triangleAmbientHomeomorph_image_triangle]
      exact ⟨z.1, z.2, rfl⟩⟩
  invFun z :=
    ⟨triangleAmbientHomeomorph.symm z.val, by
      have hz :
          triangleAmbientHomeomorph
              (triangleAmbientHomeomorph.symm z.val) ∈
            triangleAmbientHomeomorph ''
              Moise.standardTrianglePlaneComplex.support := by
        rw [triangleAmbientHomeomorph_image_triangle]
        simpa using z.property
      rcases hz with ⟨w, hw, heq⟩
      exact triangleAmbientHomeomorph.injective heq.symm ▸ hw⟩
  left_inv := by
    intro z
    apply Subtype.ext
    exact triangleAmbientHomeomorph.symm_apply_apply z.1
  right_inv := by
    intro z
    apply PolygonCell.ext
    exact triangleAmbientHomeomorph.apply_symm_apply z.val
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact triangleAmbientHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact triangleAmbientHomeomorph.symm.continuous.comp PolygonCell.continuous_val
noncomputable def boundaryCircleHomeomorph :
    StandardTriangleBoundary ≃ₜ Circle where
  toFun z :=
    ⟨triangleAmbientHomeomorph z.1, by
      change triangleAmbientHomeomorph z.1 ∈ Metric.sphere 0 1
      rw [← triangleAmbientHomeomorph_image_boundary]
      exact ⟨z.1, z.2, rfl⟩⟩
  invFun z :=
    ⟨triangleAmbientHomeomorph.symm z, by
      have hz :
          triangleAmbientHomeomorph
              (triangleAmbientHomeomorph.symm z) ∈
            triangleAmbientHomeomorph ''
              frontier Moise.standardTrianglePlaneComplex.support := by
        rw [triangleAmbientHomeomorph_image_boundary]
        rw [triangleAmbientHomeomorph.apply_symm_apply]
        rw [Metric.mem_sphere, dist_zero_right]
        exact Circle.norm_coe z
      rcases hz with ⟨w, hw, heq⟩
      exact triangleAmbientHomeomorph.injective heq.symm ▸ hw⟩
  left_inv := by
    intro z
    apply Subtype.ext
    exact triangleAmbientHomeomorph.symm_apply_apply z.1
  right_inv := by
    intro z
    apply Circle.ext
    exact triangleAmbientHomeomorph.apply_symm_apply z
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact triangleAmbientHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact triangleAmbientHomeomorph.symm.continuous.comp continuous_subtype_val
def boundaryInclusion : C(StandardTriangleBoundary, StandardTriangle) where
  toFun z :=
    ⟨z.1, Moise.standardTrianglePlaneComplex.isCompact_support.isClosed.frontier_subset z.2⟩
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
@[simp]
theorem triangleDiskHomeomorph_boundary (z : StandardTriangleBoundary) :
    triangleDiskHomeomorph (boundaryInclusion z) =
      PolygonCell.ofCircle 3 (boundaryCircleHomeomorph z) := by
  apply PolygonCell.ext
  rfl
noncomputable def cellHomeomorph : PolygonCell 3 ≃ₜ StandardTriangle :=
  (PolygonCell.radialHomeomorph
      (circleBoundaryHomeomorph.trans boundaryCircleHomeomorph)).trans
    triangleDiskHomeomorph.symm
@[simp]
theorem cellHomeomorph_ofCircle (z : Circle) :
    cellHomeomorph (PolygonCell.ofCircle 3 z) =
      boundaryInclusion (circleBoundaryHomeomorph z) := by
  apply triangleDiskHomeomorph.injective
  rw [cellHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, PolygonCell.radialHomeomorph_ofCircle,
    triangleDiskHomeomorph_boundary]
  rfl
theorem cellHomeomorph_side (i : Fin 3) (t : unitInterval) :
    cellHomeomorph (PolygonCell.side i t) =
      ⟨AffineMap.lineMap (k := ℝ)
          (Moise.standardTriangleVertex i)
          (Moise.standardTriangleVertex (finRotate 3 i)) t,
        by
          have hfrontier :
              AffineMap.lineMap (k := ℝ)
                  (Moise.standardTriangleVertex i)
                  (Moise.standardTriangleVertex (finRotate 3 i)) t ∈
                frontier Moise.standardTrianglePlaneComplex.support := by
            have heq := congrArg Subtype.val
              (circleBoundaryHomeomorph_side i t)
            change
              (circleBoundaryHomeomorph
                  (Circle.exp (PolygonCell.sideAngle i t))).1 =
                AffineMap.lineMap (k := ℝ)
                  (Moise.standardTriangleVertex i)
                  (Moise.standardTriangleVertex (finRotate 3 i)) t at heq
            rw [← heq]
            exact (circleBoundaryHomeomorph
              (Circle.exp (PolygonCell.sideAngle i t))).2
          exact
            Moise.standardTrianglePlaneComplex.isCompact_support.isClosed.frontier_subset
              hfrontier⟩ := by
  rw [show PolygonCell.side i t =
      PolygonCell.ofCircle 3
        (Circle.exp (PolygonCell.sideAngle i t)) by rfl,
    cellHomeomorph_ofCircle]
  apply Subtype.ext
  change
    (circleBoundaryHomeomorph
        (Circle.exp (PolygonCell.sideAngle i t))).1 =
      AffineMap.lineMap (k := ℝ)
        (Moise.standardTriangleVertex i)
        (Moise.standardTriangleVertex (finRotate 3 i)) t
  exact congrArg Subtype.val (circleBoundaryHomeomorph_side i t)
end TriangleCell
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.GeometricTriangulationRealization -/
section
open Set Topology
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace GeometricTriangulation
variable {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S)
private theorem orientedEdge_eq_or_eq_flip_of_edge_eq
    {d e : OrientedEdge T.Edge} (h : d.edge = e.edge) :
    d = e ∨ d = e.flip := by
  cases d <;> cases e <;> simp_all [OrientedEdge.edge, OrientedEdge.flip]
noncomputable def faceCellHomeomorph (f : T.Triangle) :
    PolygonCell 3 ≃ₜ T.toIntrinsic.ClosedFace f :=
  TriangleCell.cellHomeomorph.trans
    (T.toIntrinsic.facePlaneHomeomorph f).symm
@[simp]
theorem faceVertexEmbedding_eq_cyclic (f : T.Triangle) (i : Fin 3) :
    T.toIntrinsic.faceVertexEmbedding f i =
      T.toIntrinsic.faceVertex f (ZMod.finEquiv 3 i) := by
  erw [← T.toIntrinsic.faceVertexEmbedding_cyclic]
  simp
theorem faceCellHomeomorph_side (f : T.Triangle) (i : Fin 3)
    (r : unitInterval) :
    ((T.faceCellHomeomorph f) (PolygonCell.side i r)).1.1 =
      AffineMap.lineMap (k := ℝ)
        (Pi.single (T.toIntrinsic.faceVertexEmbedding f i) (1 : ℝ) :
          T.toIntrinsic.Vertex → ℝ)
        (Pi.single (T.toIntrinsic.faceVertexEmbedding f (finRotate 3 i)) (1 : ℝ) :
          T.toIntrinsic.Vertex → ℝ) r := by
  erw [faceCellHomeomorph, Homeomorph.trans_apply,
    TriangleCell.cellHomeomorph_side,
    T.toIntrinsic.facePlaneHomeomorph_symm_val]
  change T.toIntrinsic.facePlaneInverseAffine f
      (AffineMap.lineMap (Moise.standardTriangleVertex i)
        (Moise.standardTriangleVertex (finRotate 3 i)) (r : ℝ)) = _
  erw [AffineMap.apply_lineMap,
    T.toIntrinsic.facePlaneInverseAffine_standardVertex f i,
    T.toIntrinsic.facePlaneInverseAffine_standardVertex f (finRotate 3 i)]
noncomputable def cyclicFace (f : T.toFiniteCyclicPresentation.Face) : T.Triangle :=
  T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv.symm f
@[simp]
theorem cyclicFace_finiteCyclicFaceEquiv (f : T.Triangle) :
    T.cyclicFace
      (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f) = f :=
  T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv.symm_apply_apply f
@[simp]
theorem finiteCyclicFaceEquiv_cyclicFace
    (f : T.toFiniteCyclicPresentation.Face) :
    T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv (T.cyclicFace f) = f :=
  T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv.apply_symm_apply f
theorem cyclicBoundaryLength (f : T.toFiniteCyclicPresentation.Face) :
    (T.toFiniteCyclicPresentation.boundary f).length = 3 := by
  erw [← T.finiteCyclicFaceEquiv_cyclicFace f]
  exact (T.toFiniteSurfaceTriangulation.toFiniteCyclicPresentation_boundary_faceEquiv_length
    (T.cyclicFace f)).trans
      (T.triangleBoundary_length (T.cyclicFace f))
noncomputable def polygonFaceHomeomorph
    (f : T.toFiniteCyclicPresentation.Face) :
    PolygonCell (T.toFiniteCyclicPresentation.boundary f).length ≃ₜ
      T.toIntrinsic.ClosedFace (T.cyclicFace f) :=
  (PolygonCell.castHomeomorph (T.cyclicBoundaryLength f)).trans
    (T.faceCellHomeomorph (T.cyclicFace f))
noncomputable def polygonalPreMap :
    T.toFiniteCyclicPresentation.PolygonalPreRealization → T.realization :=
  fun x => (T.polygonFaceHomeomorph x.1 x.2).1
theorem continuous_polygonalPreMap : Continuous T.polygonalPreMap := by
  apply continuous_sigma
  intro f
  exact continuous_subtype_val.comp (T.polygonFaceHomeomorph f).continuous
noncomputable def cyclicOrientedEdge
    (o : T.toFiniteCyclicPresentation.BoundaryOccurrence) :
    OrientedEdge T.Edge :=
  T.orientedFaceEdge (T.cyclicFace o.1)
    (ZMod.finEquiv 3 (Fin.cast (T.cyclicBoundaryLength o.1) o.2))
noncomputable def cyclicOccurrence
    (f : T.toFiniteCyclicPresentation.Face) (i : Fin 3) :
    T.toFiniteCyclicPresentation.BoundaryOccurrence :=
  ⟨f, Fin.cast (T.cyclicBoundaryLength f).symm i⟩
@[simp]
theorem cyclicOccurrence_face
    (f : T.toFiniteCyclicPresentation.Face) (i : Fin 3) :
    (T.cyclicOccurrence f i).1 = f :=
  rfl
@[simp]
theorem cyclicOccurrence_index_cast
    (f : T.toFiniteCyclicPresentation.Face) (i : Fin 3) :
    Fin.cast (T.cyclicBoundaryLength f) (T.cyclicOccurrence f i).2 = i := by
  apply Fin.ext
  rfl
@[simp]
theorem cyclicOrientedEdge_cyclicOccurrence
    (f : T.toFiniteCyclicPresentation.Face) (i : Fin 3) :
    T.cyclicOrientedEdge (T.cyclicOccurrence f i) =
      T.orientedFaceEdge (T.cyclicFace f) (ZMod.finEquiv 3 i) := by
  simp [cyclicOrientedEdge, cyclicOccurrence]
  exact congrArg (fun j : Fin 3 => T.orientedFaceEdge (T.cyclicFace f) (ZMod.finEquiv 3 j)) (Fin.ext rfl)
@[simp]
theorem finiteCyclicDartEquiv_cyclicOrientedEdge
    (o : T.toFiniteCyclicPresentation.BoundaryOccurrence) :
    T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv
        (T.cyclicOrientedEdge o) = o.dart := by
  obtain ⟨p, rfl⟩ :=
    T.toFiniteSurfaceTriangulation.finiteCyclicOccurrenceEquiv.surjective o
  change T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv
      (T.cyclicOrientedEdge
        (T.toFiniteSurfaceTriangulation.finiteCyclicOccurrenceEquiv p)) =
    (T.toFiniteCyclicPresentation.boundary
      (T.toFiniteSurfaceTriangulation.finiteCyclicOccurrenceEquiv p).1).get
        (T.toFiniteSurfaceTriangulation.finiteCyclicOccurrenceEquiv p).2
  erw [T.toFiniteSurfaceTriangulation.finiteCyclicOccurrenceEquiv_dart]
  congr 1
  rcases p with ⟨f, i⟩
  change T.cyclicOrientedEdge
      (T.toFiniteSurfaceTriangulation.finiteCyclicOccurrenceEquiv ⟨f, i⟩) =
    (T.triangleBoundary f).get i
  erw [T.triangleBoundary_get]
  simp only [cyclicOrientedEdge, cyclicFace,
    FiniteSurfaceTriangulation.finiteCyclicOccurrenceEquiv]
  congr
  exact T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv.symm_apply_apply f
@[simp]
theorem finiteCyclicDartEquiv_flip (d : OrientedEdge T.Edge) :
    T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv d.flip =
      (T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv d).flip := by
  cases d <;> rfl
@[simp]
theorem orientedEdgeSource_flip (d : OrientedEdge T.Edge) :
    T.orientedEdgeSource d.flip = T.orientedEdgeTarget d := by
  cases d <;> rfl
@[simp]
theorem orientedEdgeTarget_flip (d : OrientedEdge T.Edge) :
    T.orientedEdgeTarget d.flip = T.orientedEdgeSource d := by
  cases d <;> rfl
theorem polygonFaceHomeomorph_side
    (f : T.toFiniteCyclicPresentation.Face)
    (i : Fin (T.toFiniteCyclicPresentation.boundary f).length)
    (r : unitInterval) :
    ((T.polygonFaceHomeomorph f) (PolygonCell.side i r)).1.1 =
      AffineMap.lineMap (k := ℝ)
        (Pi.single
          (T.toIntrinsic.faceVertexEmbedding (T.cyclicFace f)
            (Fin.cast (T.cyclicBoundaryLength f) i)) (1 : ℝ) :
          T.toIntrinsic.Vertex → ℝ)
        (Pi.single
          (T.toIntrinsic.faceVertexEmbedding (T.cyclicFace f)
            (finRotate 3 (Fin.cast (T.cyclicBoundaryLength f) i))) (1 : ℝ) :
          T.toIntrinsic.Vertex → ℝ) r := by
  erw [polygonFaceHomeomorph, Homeomorph.trans_apply,
    PolygonCell.castHomeomorph_side, T.faceCellHomeomorph_side]
theorem polygonFaceHomeomorph_side_oriented
    (o : T.toFiniteCyclicPresentation.BoundaryOccurrence)
    (r : unitInterval) :
    ((T.polygonFaceHomeomorph o.1) (PolygonCell.side o.2 r)).1.1 =
      AffineMap.lineMap (k := ℝ)
        (Pi.single (T.orientedEdgeSource (T.cyclicOrientedEdge o)) (1 : ℝ) :
          T.Vertex → ℝ)
        (Pi.single (T.orientedEdgeTarget (T.cyclicOrientedEdge o)) (1 : ℝ) :
          T.Vertex → ℝ) r := by
  erw [T.polygonFaceHomeomorph_side]
  erw [cyclicOrientedEdge, T.orientedFaceEdge_source, T.orientedFaceEdge_target,
    T.faceVertexEmbedding_eq_cyclic]
  congr 3
  erw [T.faceVertexEmbedding_eq_cyclic]
  apply congrArg (T.toIntrinsic.faceVertex (T.cyclicFace o.1))
  have hrotate (i : Fin 3) :
      ZMod.finEquiv 3 (finRotate 3 i) = ZMod.finEquiv 3 i + 1 := by
    fin_cases i <;> rfl
  exact hrotate _
theorem exists_orientedEdgeParameter
    (d : OrientedEdge T.Edge) (x : T.realization)
    (hx : x ∈ T.toIntrinsic.faceCarrier d.edge.1) :
    ∃ r : unitInterval,
      x.1 = AffineMap.lineMap (k := ℝ)
        (Pi.single (T.orientedEdgeSource d) (1 : ℝ) : T.Vertex → ℝ)
        (Pi.single (T.orientedEdgeTarget d) (1 : ℝ) : T.Vertex → ℝ) r := by
  let a := T.orientedEdgeSource d
  let b := T.orientedEdgeTarget d
  have hab : d.edge.1 = {a, b} := by
    cases d with
    | pos e => exact T.edge_eq_pair e
    | neg e =>
        simpa [a, b, orientedEdgeSource, orientedEdgeTarget,
          OrientedEdge.edge, Finset.pair_comm] using T.edge_eq_pair e
  have hne : a ≠ b := by
    cases d with
    | pos e => exact T.edgeSource_ne_edgeTarget e
    | neg e => exact (T.edgeSource_ne_edgeTarget e).symm
  let r : unitInterval :=
    ⟨x.1 b, mem_Icc_of_mem_stdSimplex x.2.1 b⟩
  have hsum : x.1 a + x.1 b = 1 := by
    calc
      x.1 a + x.1 b = ∑ v ∈ d.edge.1, x.1 v := by
        erw [hab]
        simp [hne]
      _ = ∑ v, x.1 v := Finset.sum_subset (Finset.subset_univ d.edge.1)
        (fun v _ hv => hx v hv)
      _ = 1 := x.2.1.2
  refine ⟨r, ?_⟩
  funext v
  erw [AffineMap.lineMap_apply_module]
  by_cases hva : v = a
  · subst v
    simp [a, b, r, hne]
    linarith
  · by_cases hvb : v = b
    · subst v
      simp [a, b, r, hne]
    · have hv : v ∉ d.edge.1 := by
        erw [hab]
        simp [hva, hvb]
      erw [hx v hv]
      simp [a, b, r, hva, hvb]
theorem polygonalPreMap_pairing_eq
    (pairing : T.toFiniteCyclicPresentation.BoundaryPairing)
    (r : unitInterval) :
    T.polygonalPreMap (pairing.identification.source.point r) =
      T.polygonalPreMap
        (pairing.identification.target.point
          (pairing.identification.parameter r)) := by
  apply Subtype.ext
  change
    ((T.polygonFaceHomeomorph pairing.source.1)
      (PolygonCell.side pairing.source.2 r)).1.1 =
    ((T.polygonFaceHomeomorph pairing.target.1)
      (PolygonCell.side pairing.target.2
        (pairing.direction.homeomorph r))).1.1
  erw [T.polygonFaceHomeomorph_side_oriented,
    T.polygonFaceHomeomorph_side_oriented]
  cases hdirection : pairing.direction with
  | same =>
      have hcompatible : pairing.target.dart = pairing.source.dart := by
        simpa only [hdirection] using pairing.compatible
      have hedge :
          T.cyclicOrientedEdge pairing.target =
            T.cyclicOrientedEdge pairing.source := by
        apply T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv.injective
        erw [T.finiteCyclicDartEquiv_cyclicOrientedEdge,
          T.finiteCyclicDartEquiv_cyclicOrientedEdge, hcompatible]
      simp only [PolygonGluing.ParameterDirection.homeomorph_same_apply]
      erw [hedge]
  | opposite =>
      have hcompatible :
          pairing.target.dart = pairing.source.dart.flip := by
        simpa only [hdirection] using pairing.compatible
      have hedge :
          T.cyclicOrientedEdge pairing.target =
            (T.cyclicOrientedEdge pairing.source).flip := by
        apply T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv.injective
        erw [T.finiteCyclicDartEquiv_cyclicOrientedEdge,
          T.finiteCyclicDartEquiv_flip,
          T.finiteCyclicDartEquiv_cyclicOrientedEdge, hcompatible]
      simp only [PolygonGluing.ParameterDirection.homeomorph_opposite_apply]
      erw [hedge, T.orientedEdgeSource_flip, T.orientedEdgeTarget_flip,
        unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]
theorem polygonalPreMap_respects
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    {x y : T.toFiniteCyclicPresentation.PolygonalPreRealization}
    (hxy : T.toFiniteCyclicPresentation.PolygonalGluingRel valid x y) :
    T.polygonalPreMap x = T.polygonalPreMap y := by
  induction hxy with
  | rel x y h =>
      cases h with
      | glue identification hidentification r =>
          rcases hidentification with ⟨pairing, rfl⟩
          exact T.polygonalPreMap_pairing_eq pairing r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
noncomputable def polygonalRealizationMap
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid) :
    T.toFiniteCyclicPresentation.PolygonalRealization valid → T.realization :=
  Quotient.lift T.polygonalPreMap fun _ _ h => T.polygonalPreMap_respects valid h
theorem continuous_polygonalRealizationMap
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid) :
    Continuous (T.polygonalRealizationMap valid) :=
  T.continuous_polygonalPreMap.quotient_lift fun _ _ h =>
    T.polygonalPreMap_respects valid h
theorem polygonalMk_side_eq_of_orientedEdge_eq
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    {o p : T.toFiniteCyclicPresentation.BoundaryOccurrence}
    (hop : o ≠ p) (hedge : T.cyclicOrientedEdge p = T.cyclicOrientedEdge o)
    (r : unitInterval) :
    T.toFiniteCyclicPresentation.polygonalMk valid
        ((T.toFiniteCyclicPresentation.occurrenceSide o).point r) =
      T.toFiniteCyclicPresentation.polygonalMk valid
        ((T.toFiniteCyclicPresentation.occurrenceSide p).point r) := by
  have hdart : p.dart = o.dart := by
    erw [← T.finiteCyclicDartEquiv_cyclicOrientedEdge,
      ← T.finiteCyclicDartEquiv_cyclicOrientedEdge, hedge]
  have hedgeName : p.edge = o.edge := congrArg FiniteCyclicPresentation.edgeOfDart hdart
  have hsource :=
    T.toFiniteCyclicPresentation.not_isBoundaryEdge_of_ne_of_edge_eq hop hedgeName
  have htarget : ¬T.toFiniteCyclicPresentation.IsBoundaryEdge p.edge := by
    erw [hedgeName]
    exact hsource
  let pairing : T.toFiniteCyclicPresentation.BoundaryPairing :=
    { source := o
      target := p
      source_ne_target := hop
      source_not_boundary := hsource
      target_not_boundary := htarget
      direction := .same
      compatible := hdart }
  have h :=
    T.toFiniteCyclicPresentation.polygonalMk_pairing_eq valid pairing r
  change T.toFiniteCyclicPresentation.polygonalMk valid
      ((T.toFiniteCyclicPresentation.occurrenceSide o).point r) =
    T.toFiniteCyclicPresentation.polygonalMk valid
      ((T.toFiniteCyclicPresentation.occurrenceSide p).point r) at h
  exact h
theorem polygonalMk_side_eq_of_orientedEdge_eq_flip
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    {o p : T.toFiniteCyclicPresentation.BoundaryOccurrence}
    (hop : o ≠ p)
    (hedge : T.cyclicOrientedEdge p = (T.cyclicOrientedEdge o).flip)
    (r : unitInterval) :
    T.toFiniteCyclicPresentation.polygonalMk valid
        ((T.toFiniteCyclicPresentation.occurrenceSide o).point r) =
      T.toFiniteCyclicPresentation.polygonalMk valid
        ((T.toFiniteCyclicPresentation.occurrenceSide p).point
          (unitInterval.symm r)) := by
  have hdart : p.dart = o.dart.flip := by
    calc
      p.dart =
          T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv
            (T.cyclicOrientedEdge p) :=
        (T.finiteCyclicDartEquiv_cyclicOrientedEdge p).symm
      _ = T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv
          (T.cyclicOrientedEdge o).flip := congrArg _ hedge
      _ = (T.toFiniteSurfaceTriangulation.finiteCyclicDartEquiv
          (T.cyclicOrientedEdge o)).flip :=
        T.finiteCyclicDartEquiv_flip _
      _ = o.dart.flip :=
        congrArg SurfaceCellComplex.SignedDart.flip
          (T.finiteCyclicDartEquiv_cyclicOrientedEdge o)
  have hedgeName : p.edge = o.edge := by
    change FiniteCyclicPresentation.edgeOfDart p.dart =
      FiniteCyclicPresentation.edgeOfDart o.dart
    erw [hdart]
    cases o.dart <;> rfl
  have hsource :=
    T.toFiniteCyclicPresentation.not_isBoundaryEdge_of_ne_of_edge_eq hop hedgeName
  have htarget : ¬T.toFiniteCyclicPresentation.IsBoundaryEdge p.edge := by
    erw [hedgeName]
    exact hsource
  let pairing : T.toFiniteCyclicPresentation.BoundaryPairing :=
    { source := o
      target := p
      source_ne_target := hop
      source_not_boundary := hsource
      target_not_boundary := htarget
      direction := .opposite
      compatible := hdart }
  have h :=
    T.toFiniteCyclicPresentation.polygonalMk_pairing_eq valid pairing r
  change T.toFiniteCyclicPresentation.polygonalMk valid
      ((T.toFiniteCyclicPresentation.occurrenceSide o).point r) =
    T.toFiniteCyclicPresentation.polygonalMk valid
      ((T.toFiniteCyclicPresentation.occurrenceSide p).point
        (unitInterval.symm r)) at h
  exact h
noncomputable def faceQuotientMap
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (f : T.toFiniteCyclicPresentation.Face) :
    T.toIntrinsic.ClosedFace (T.cyclicFace f) →
      T.toFiniteCyclicPresentation.PolygonalRealization valid :=
  fun x => T.toFiniteCyclicPresentation.polygonalMk valid
    ⟨f, (T.polygonFaceHomeomorph f).symm x⟩
noncomputable def closedFaceCastHomeomorph
    {f g : T.Triangle} (h : f = g) :
    T.toIntrinsic.ClosedFace f ≃ₜ T.toIntrinsic.ClosedFace g := by
  subst g
  exact Homeomorph.refl _
@[simp]
theorem closedFaceCastHomeomorph_val
    {f g : T.Triangle} (h : f = g)
    (x : T.toIntrinsic.ClosedFace f) :
    (T.closedFaceCastHomeomorph h x).1 = x.1 := by
  subst g
  rfl
theorem continuous_faceQuotientMap
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (f : T.toFiniteCyclicPresentation.Face) :
    Continuous (T.faceQuotientMap valid f) :=
  T.toFiniteCyclicPresentation.continuous_polygonalMk valid |>.comp
    (continuous_sigmaMk.comp (T.polygonFaceHomeomorph f).symm.continuous)
theorem faceQuotientMap_congr
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    {f g : T.toFiniteCyclicPresentation.Face} (hfg : f = g)
    (x : T.toIntrinsic.ClosedFace (T.cyclicFace f))
    (y : T.toIntrinsic.ClosedFace (T.cyclicFace g))
    (hxy : x.1 = y.1) :
    T.faceQuotientMap valid f x = T.faceQuotientMap valid g y := by
  subst g
  have hxy' : x = y := Subtype.ext hxy
  subst y
  rfl
@[simp]
theorem faceQuotientMap_faceHomeomorph
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (f : T.toFiniteCyclicPresentation.Face)
    (z : PolygonCell (T.toFiniteCyclicPresentation.boundary f).length) :
    T.faceQuotientMap valid f (T.polygonFaceHomeomorph f z) =
      T.toFiniteCyclicPresentation.polygonalMk valid ⟨f, z⟩ := by
  simp [faceQuotientMap]
theorem faceQuotientMap_eq_of_inter_card_two
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    {f g : T.toFiniteCyclicPresentation.Face} (hfg : f ≠ g)
    (hcard : ((T.cyclicFace f).1 ∩ (T.cyclicFace g).1).card = 2)
    (x : T.realization)
    (hxf : x ∈ T.toIntrinsic.faceCarrier (T.cyclicFace f).1)
    (hxg : x ∈ T.toIntrinsic.faceCarrier (T.cyclicFace g).1) :
    T.faceQuotientMap valid f ⟨x, hxf⟩ =
      T.faceQuotientMap valid g ⟨x, hxg⟩ := by
  let e : T.Edge :=
    ⟨(T.cyclicFace f).1 ∩ (T.cyclicFace g).1, by
      change (T.cyclicFace f).1 ∩ (T.cyclicFace g).1 ∈
        T.faces.biUnion fun t => t.powersetCard 2
      apply Finset.mem_biUnion.mpr
      exact ⟨(T.cyclicFace f).1, (T.cyclicFace f).2,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hcard⟩⟩⟩
  have hef : e.1 ⊆ (T.cyclicFace f).1 := Finset.inter_subset_left
  have heg : e.1 ⊆ (T.cyclicFace g).1 := Finset.inter_subset_right
  obtain ⟨i, hi⟩ :=
    T.toIntrinsic.exists_faceEdge_eq_of_subset (T.cyclicFace f) e hef
  obtain ⟨j, hj⟩ :=
    T.toIntrinsic.exists_faceEdge_eq_of_subset (T.cyclicFace g) e heg
  let oi : Fin 3 := (ZMod.finEquiv 3).symm i
  let oj : Fin 3 := (ZMod.finEquiv 3).symm j
  have hoedge :
      (T.cyclicOrientedEdge (T.cyclicOccurrence f oi)).edge = e := by
    rw [cyclicOrientedEdge_cyclicOccurrence, T.orientedFaceEdge_edge]
    exact (congrArg (T.toIntrinsic.faceEdge (T.cyclicFace f)) ((ZMod.finEquiv 3).apply_symm_apply i)).trans hi
  have hpedge :
      (T.cyclicOrientedEdge (T.cyclicOccurrence g oj)).edge = e := by
    rw [cyclicOrientedEdge_cyclicOccurrence, T.orientedFaceEdge_edge]
    exact (congrArg (T.toIntrinsic.faceEdge (T.cyclicFace g)) ((ZMod.finEquiv 3).apply_symm_apply j)).trans hj
  have hxedge : x ∈ T.toIntrinsic.faceCarrier e.1 := by
    erw [← T.toIntrinsic.faceCarrier_inter]
    exact ⟨hxf, hxg⟩
  obtain ⟨r, hxr⟩ :=
    T.exists_orientedEdgeParameter
      (T.cyclicOrientedEdge (T.cyclicOccurrence f oi)) x
      (hoedge ▸ hxedge)
  have hop : T.cyclicOccurrence f oi ≠ T.cyclicOccurrence g oj := by
    intro hop
    apply hfg
    exact congrArg Sigma.fst hop
  rcases orientedEdge_eq_or_eq_flip_of_edge_eq T
      (hpedge.trans hoedge.symm) with horiented | horiented
  · have hfo' :
        T.polygonFaceHomeomorph (T.cyclicOccurrence f oi).1
            (PolygonCell.side (T.cyclicOccurrence f oi).2 r) =
          ⟨x, by simpa using hxf⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      erw [T.polygonFaceHomeomorph_side_oriented]
      exact hxr.symm
    have hfo :
        T.polygonFaceHomeomorph f
            (PolygonCell.side (T.cyclicOccurrence f oi).2 r) = ⟨x, hxf⟩ := by
      apply Subtype.ext
      exact congrArg Subtype.val hfo'
    have hgo' :
        T.polygonFaceHomeomorph (T.cyclicOccurrence g oj).1
            (PolygonCell.side (T.cyclicOccurrence g oj).2 r) =
          ⟨x, by simpa using hxg⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      erw [T.polygonFaceHomeomorph_side_oriented, horiented]
      exact hxr.symm
    have hgo :
        T.polygonFaceHomeomorph g
            (PolygonCell.side (T.cyclicOccurrence g oj).2 r) = ⟨x, hxg⟩ := by
      apply Subtype.ext
      exact congrArg Subtype.val hgo'
    erw [← hfo, ← hgo, T.faceQuotientMap_faceHomeomorph,
      T.faceQuotientMap_faceHomeomorph]
    exact T.polygonalMk_side_eq_of_orientedEdge_eq valid hop horiented r
  · have hfo' :
        T.polygonFaceHomeomorph (T.cyclicOccurrence f oi).1
            (PolygonCell.side (T.cyclicOccurrence f oi).2 r) =
          ⟨x, by simpa using hxf⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      erw [T.polygonFaceHomeomorph_side_oriented]
      exact hxr.symm
    have hfo :
        T.polygonFaceHomeomorph f
            (PolygonCell.side (T.cyclicOccurrence f oi).2 r) = ⟨x, hxf⟩ := by
      apply Subtype.ext
      exact congrArg Subtype.val hfo'
    have hgo' :
        T.polygonFaceHomeomorph (T.cyclicOccurrence g oj).1
            (PolygonCell.side (T.cyclicOccurrence g oj).2
              (unitInterval.symm r)) =
          ⟨x, by simpa using hxg⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      erw [T.polygonFaceHomeomorph_side_oriented, horiented,
        T.orientedEdgeSource_flip, T.orientedEdgeTarget_flip,
        unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]
      exact hxr.symm
    have hgo :
        T.polygonFaceHomeomorph g
            (PolygonCell.side (T.cyclicOccurrence g oj).2
              (unitInterval.symm r)) = ⟨x, hxg⟩ := by
      apply Subtype.ext
      exact congrArg Subtype.val hgo'
    erw [← hfo, ← hgo, T.faceQuotientMap_faceHomeomorph,
      T.faceQuotientMap_faceHomeomorph]
    exact T.polygonalMk_side_eq_of_orientedEdge_eq_flip valid hop horiented r
private theorem card_inter_eq_two_of_faceAdjacentAtVertex_of_ne
    {v : T.Vertex} {f g : T.Triangle}
    (hfg : f ≠ g)
    (hadj : TriangleFamily.FaceAdjacentAtVertex T.faces v f g) :
    (f.1 ∩ g.1).card = 2 := by
  rcases hadj with ⟨e, hecard, _hve, hef, heg⟩
  have heinter : e ⊆ f.1 ∩ g.1 := by
    intro w hw
    exact Finset.mem_inter.mpr ⟨hef hw, heg hw⟩
  have hlower : 2 ≤ (f.1 ∩ g.1).card := by
    erw [← hecard]
    exact Finset.card_le_card heinter
  have hupper : (f.1 ∩ g.1).card ≤ 2 := by
    by_contra hnot
    have hthree : 3 ≤ (f.1 ∩ g.1).card := by omega
    have hinterf : f.1 ∩ g.1 = f.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        erw [T.triangle_card f]
        exact hthree)
    have hinterg : f.1 ∩ g.1 = g.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        erw [T.triangle_card g]
        exact hthree)
    exact hfg (Subtype.ext (hinterf.symm.trans hinterg))
  omega
private theorem card_inter_le_two_of_ne
    {f g : T.Triangle} (hfg : f ≠ g) :
    (f.1 ∩ g.1).card ≤ 2 := by
  by_contra hnot
  have hthree : 3 ≤ (f.1 ∩ g.1).card := by omega
  have hinterf : f.1 ∩ g.1 = f.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
      erw [T.triangle_card f]
      exact hthree)
  have hinterg : f.1 ∩ g.1 = g.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
      erw [T.triangle_card g]
      exact hthree)
  exact hfg (Subtype.ext (hinterf.symm.trans hinterg))
theorem faceQuotientMap_eq_vertexPoint_of_faceAdjacentAtVertex
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (v : T.toIntrinsic.UsedVertex) {f g : T.Triangle}
    (hvf : v.1 ∈ f.1) (hvg : v.1 ∈ g.1)
    (hadj : TriangleFamily.FaceAdjacentAtVertex T.faces v.1 f g) :
    T.faceQuotientMap valid
        (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f)
        ⟨T.toIntrinsic.vertexPoint v,
          by
            erw [T.cyclicFace_finiteCyclicFaceEquiv,
              T.toIntrinsic.vertexPoint_mem_faceCarrier_iff]
            exact hvf⟩ =
      T.faceQuotientMap valid
        (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv g)
        ⟨T.toIntrinsic.vertexPoint v,
          by
            erw [T.cyclicFace_finiteCyclicFaceEquiv,
              T.toIntrinsic.vertexPoint_mem_faceCarrier_iff]
            exact hvg⟩ := by
  by_cases hfg : f = g
  · subst g
    rfl
  · have hpacked :
        T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f ≠
          T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv g :=
      T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv.injective.ne hfg
    have hcyclic :
        T.cyclicFace (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f) ≠
          T.cyclicFace
            (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv g) := by
      erw [T.cyclicFace_finiteCyclicFaceEquiv,
        T.cyclicFace_finiteCyclicFaceEquiv]
      exact hfg
    apply T.faceQuotientMap_eq_of_inter_card_two valid hpacked
      (T.card_inter_eq_two_of_faceAdjacentAtVertex_of_ne hcyclic (by
        simpa only [T.cyclicFace_finiteCyclicFaceEquiv] using hadj))
theorem faceQuotientMap_eq_vertexPoint
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces)
    (v : T.toIntrinsic.UsedVertex) (f g : T.Triangle)
    (hvf : v.1 ∈ f.1) (hvg : v.1 ∈ g.1) :
    T.faceQuotientMap valid
        (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f)
        ⟨T.toIntrinsic.vertexPoint v,
          by
            erw [T.cyclicFace_finiteCyclicFaceEquiv,
              T.toIntrinsic.vertexPoint_mem_faceCarrier_iff]
            exact hvf⟩ =
      T.faceQuotientMap valid
        (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv g)
        ⟨T.toIntrinsic.vertexPoint v,
          by
            erw [T.cyclicFace_finiteCyclicFaceEquiv,
              T.toIntrinsic.vertexPoint_mem_faceCarrier_iff]
            exact hvg⟩ := by
  have hpath := hstar v.1 f g hvf hvg
  induction hpath with
  | refl => rfl
  | tail hpath hstep ih =>
      have hvleft :
          v.1 ∈ _ :=
        TriangleFamily.mem_of_reflTransGen_faceAdjacentAtVertex hvf hpath
      have hvright :
          v.1 ∈ _ :=
        TriangleFamily.mem_right_of_faceAdjacentAtVertex hstep
      exact (ih hvleft).trans
        (T.faceQuotientMap_eq_vertexPoint_of_faceAdjacentAtVertex
          valid v hvleft hvright hstep)
theorem faceQuotientMap_eq_of_mem
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces)
    (f g : T.toFiniteCyclicPresentation.Face) (x : T.realization)
    (hxf : x ∈ T.toIntrinsic.faceCarrier (T.cyclicFace f).1)
    (hxg : x ∈ T.toIntrinsic.faceCarrier (T.cyclicFace g).1) :
    T.faceQuotientMap valid f ⟨x, hxf⟩ =
      T.faceQuotientMap valid g ⟨x, hxg⟩ := by
  by_cases hfg : f = g
  · subst g
    rfl
  have hcyclic : T.cyclicFace f ≠ T.cyclicFace g := by
    intro h
    apply hfg
    calc
      f = T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv
          (T.cyclicFace f) := (T.finiteCyclicFaceEquiv_cyclicFace f).symm
      _ = T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv
          (T.cyclicFace g) := congrArg _ h
      _ = g := T.finiteCyclicFaceEquiv_cyclicFace g
  by_cases htwo : ((T.cyclicFace f).1 ∩ (T.cyclicFace g).1).card = 2
  · exact T.faceQuotientMap_eq_of_inter_card_two valid hfg htwo x hxf hxg
  have hle : ((T.cyclicFace f).1 ∩ (T.cyclicFace g).1).card ≤ 1 := by
    have :=
      T.card_inter_le_two_of_ne hcyclic
    omega
  have hxinter :
      x ∈ T.toIntrinsic.faceCarrier
        ((T.cyclicFace f).1 ∩ (T.cyclicFace g).1) := by
    erw [← T.toIntrinsic.faceCarrier_inter]
    exact ⟨hxf, hxg⟩
  obtain ⟨v, hxv⟩ :=
    T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
      (T.cyclicFace f) Finset.inter_subset_left hle hxinter
  have hvf : v.1 ∈ (T.cyclicFace f).1 := by
    apply (T.toIntrinsic.vertexPoint_mem_faceCarrier_iff v _).mp
    erw [← hxv]
    exact hxf
  have hvg : v.1 ∈ (T.cyclicFace g).1 := by
    apply (T.toIntrinsic.vertexPoint_mem_faceCarrier_iff v _).mp
    erw [← hxv]
    exact hxg
  have hvertex := T.faceQuotientMap_eq_vertexPoint valid hstar v
    (T.cyclicFace f) (T.cyclicFace g) hvf hvg
  subst x
  let pf :=
    T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv (T.cyclicFace f)
  let pg :=
    T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv (T.cyclicFace g)
  let xf' : T.toIntrinsic.ClosedFace (T.cyclicFace pf) :=
    ⟨T.toIntrinsic.vertexPoint v, by
      erw [T.cyclicFace_finiteCyclicFaceEquiv,
        T.toIntrinsic.vertexPoint_mem_faceCarrier_iff]
      exact hvf⟩
  let xg' : T.toIntrinsic.ClosedFace (T.cyclicFace pg) :=
    ⟨T.toIntrinsic.vertexPoint v, by
      erw [T.cyclicFace_finiteCyclicFaceEquiv,
        T.toIntrinsic.vertexPoint_mem_faceCarrier_iff]
      exact hvg⟩
  have hmiddle :
      T.faceQuotientMap valid pf xf' =
        T.faceQuotientMap valid pg xg' := by
    exact hvertex
  calc
    T.faceQuotientMap valid f
        ⟨T.toIntrinsic.vertexPoint v, hxf⟩ =
        T.faceQuotientMap valid pf xf' := by
      apply T.faceQuotientMap_congr valid
        (T.finiteCyclicFaceEquiv_cyclicFace f).symm
      rfl
    _ = T.faceQuotientMap valid pg xg' := hmiddle
    _ = T.faceQuotientMap valid g
        ⟨T.toIntrinsic.vertexPoint v, hxg⟩ := by
      apply T.faceQuotientMap_congr valid
        (T.finiteCyclicFaceEquiv_cyclicFace g)
      rfl
noncomputable def realizationInverse
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (x : T.realization) :
    T.toFiniteCyclicPresentation.PolygonalRealization valid :=
  let f := T.toIntrinsic.containingFace x
  T.faceQuotientMap valid
    (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f)
    ⟨x, by
      erw [T.cyclicFace_finiteCyclicFaceEquiv]
      exact T.toIntrinsic.mem_faceCarrier_containingFace x⟩
theorem realizationInverse_eqOn_face
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces)
    (f : T.Triangle) (x : T.realization)
    (hxf : x ∈ T.toIntrinsic.faceCarrier f.1) :
    T.realizationInverse valid x =
      T.faceQuotientMap valid
        (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f)
        ⟨x, by
          erw [T.cyclicFace_finiteCyclicFaceEquiv]
          exact hxf⟩ := by
  unfold realizationInverse
  apply T.faceQuotientMap_eq_of_mem valid hstar
theorem continuous_realizationInverse
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces) :
    Continuous (T.realizationInverse valid) := by
  let carriers : T.Triangle → Set T.realization :=
    fun f => T.toIntrinsic.faceCarrier f.1
  have hfinite : LocallyFinite carriers := locallyFinite_of_finite carriers
  have hclosed : ∀ f : T.Triangle, IsClosed (carriers f) :=
    fun f => T.toIntrinsic.faceCarrier_closed f.1
  have hlocal : ∀ f : T.Triangle,
      ContinuousOn (T.realizationInverse valid) (carriers f) := by
    intro f
    erw [continuousOn_iff_continuous_restrict]
    change Continuous (fun x : T.toIntrinsic.ClosedFace f =>
      T.realizationInverse valid x.1)
    let pf := T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv f
    have hface : T.cyclicFace pf = f :=
      T.cyclicFace_finiteCyclicFaceEquiv f
    have hc : Continuous (fun x : T.toIntrinsic.ClosedFace f =>
        T.faceQuotientMap valid pf
          (T.closedFaceCastHomeomorph hface.symm x)) :=
      (T.continuous_faceQuotientMap valid pf).comp
        (T.closedFaceCastHomeomorph hface.symm).continuous
    apply hc.congr
    intro x
    symm
    refine (T.realizationInverse_eqOn_face valid hstar f x.1 x.2).trans ?_
    apply T.faceQuotientMap_congr valid rfl
    exact (T.closedFaceCastHomeomorph_val hface.symm x).symm
  exact hfinite.continuous
    T.toIntrinsic.realization_eq_iUnion_faceCarrier.symm hclosed hlocal
theorem polygonalRealizationMap_realizationInverse
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (x : T.realization) :
    T.polygonalRealizationMap valid (T.realizationInverse valid x) = x := by
  unfold realizationInverse faceQuotientMap
  change
    ((T.polygonFaceHomeomorph
      (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv
        (T.toIntrinsic.containingFace x)))
      ((T.polygonFaceHomeomorph
        (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv
          (T.toIntrinsic.containingFace x))).symm ⟨x, _⟩)).1 = x
  erw [Homeomorph.apply_symm_apply]
theorem realizationInverse_polygonalRealizationMap
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces)
    (q : T.toFiniteCyclicPresentation.PolygonalRealization valid) :
    T.realizationInverse valid (T.polygonalRealizationMap valid q) = q := by
  induction q using Quotient.inductionOn with
  | _ z =>
      rcases z with ⟨f, z⟩
      have hz :=
        (T.polygonFaceHomeomorph f z).2
      change T.realizationInverse valid (T.polygonFaceHomeomorph f z).1 = _
      erw [T.realizationInverse_eqOn_face valid hstar (T.cyclicFace f)
        (T.polygonFaceHomeomorph f z).1 hz]
      calc
        T.faceQuotientMap valid
            (T.toFiniteSurfaceTriangulation.finiteCyclicFaceEquiv
              (T.cyclicFace f))
            ⟨(T.polygonFaceHomeomorph f z).1, _⟩ =
            T.faceQuotientMap valid f (T.polygonFaceHomeomorph f z) := by
          apply T.faceQuotientMap_congr valid
            (T.finiteCyclicFaceEquiv_cyclicFace f)
          rfl
        _ = T.toFiniteCyclicPresentation.polygonalMk valid ⟨f, z⟩ :=
          T.faceQuotientMap_faceHomeomorph valid f z
noncomputable def polygonalRealizationHomeomorph
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces) :
    T.toFiniteCyclicPresentation.PolygonalRealization valid ≃ₜ T.realization where
  toFun := T.polygonalRealizationMap valid
  invFun := T.realizationInverse valid
  left_inv := T.realizationInverse_polygonalRealizationMap valid hstar
  right_inv := T.polygonalRealizationMap_realizationInverse valid
  continuous_toFun := T.continuous_polygonalRealizationMap valid
  continuous_invFun := T.continuous_realizationInverse valid hstar
theorem polygonalRealization_homeomorphic
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid)
    (hstar : TriangleFamily.IsStrongVertexStarConnected T.faces) :
    Nonempty
      (T.toFiniteCyclicPresentation.PolygonalRealization valid ≃ₜ
        T.realization) :=
  ⟨T.polygonalRealizationHomeomorph valid hstar⟩
theorem polygonalRealization_homeomorphic_of_surface
    [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
    (valid : T.toFiniteCyclicPresentation.IsSurfaceValid) :
    Nonempty
      (T.toFiniteCyclicPresentation.PolygonalRealization valid ≃ₜ
        T.realization) :=
  T.polygonalRealization_homeomorphic valid
    T.faces_isStrongVertexStarConnected
end GeometricTriangulation
section EvalHypotheses
open scoped Manifold
variable (S : Type*) [TopologicalSpace S]
variable [T2Space S] [ConnectedSpace S] [CompactSpace S]
variable [ChartedSpace (EuclideanHalfSpace 2) S]
variable [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S]
end EvalHypotheses
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.RepresentativeCarrier -/
section
namespace Complex
end Complex
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
open Complex
def quotEqvGenHomeomorph {X : Type*} [TopologicalSpace X] (r : X → X → Prop) :
    Quot r ≃ₜ Quotient (Relation.EqvGen.setoid r) where
  toFun :=
    Quot.lift
      (fun x ↦ @Quotient.mk' X (Relation.EqvGen.setoid r) x)
      fun _ _ h ↦ Quotient.sound (Relation.EqvGen.rel _ _ h)
  invFun :=
    Quotient.lift (Quot.mk r) fun _ _ h ↦ Quot.eqvGen_sound h
  left_inv := by
    intro q
    induction q using Quot.inductionOn
    rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn
    rfl
  continuous_toFun :=
    continuous_quot_lift
      (fun _ _ h ↦ Quotient.sound (Relation.EqvGen.rel _ _ h))
      continuous_quotient_mk'
  continuous_invFun :=
    Continuous.quotient_lift continuous_quot_mk fun _ _ h ↦ Quot.eqvGen_sound h
namespace PolygonCell
end PolygonCell
namespace PolygonGluing
end PolygonGluing
namespace SurfaceCellComplex
end SurfaceCellComplex
end ClassificationOfSurfaces
end Topology
end LeanEval
end

/- ClassificationOfSurfaces.WeightedCircle -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
namespace WeightedCircle
noncomputable def stretch : List ℕ → ℝ → ℝ
  | [], _ => 0
  | w :: weights, x =>
      if x ≤ 1 then w * x else w + stretch weights (x - 1)
noncomputable def unstretch : List ℕ → ℝ → ℝ
  | [], _ => 0
  | w :: weights, y =>
      if y ≤ w then y / w else 1 + unstretch weights (y - w)
def Positive (weights : List ℕ) : Prop :=
  ∀ w ∈ weights, 0 < w
theorem Positive.head {w : ℕ} {weights : List ℕ}
    (h : Positive (w :: weights)) : 0 < w :=
  h w (by simp)
theorem Positive.tail {w : ℕ} {weights : List ℕ}
    (h : Positive (w :: weights)) : Positive weights := by
  intro v hv
  exact h v (by simp [hv])
theorem sum_take_lt_sum {weights : List ℕ} (h : Positive weights)
    (i : Fin weights.length) :
    (weights.take i).sum < weights.sum := by
  induction weights with
  | nil => exact Fin.elim0 i
  | cons w weights ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [List.length_cons, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.take_zero,
          List.sum_nil, List.sum_cons, add_pos_iff]
        exact Or.inl h.head
      · simpa [List.take_succ_cons] using Nat.add_lt_add_left (ih h.tail j) w
@[simp]
theorem stretch_nil (x : ℝ) : stretch [] x = 0 :=
  rfl
@[simp]
theorem unstretch_nil (y : ℝ) : unstretch [] y = 0 :=
  rfl
@[simp]
theorem stretch_zero (weights : List ℕ) : stretch weights 0 = 0 := by
  induction weights with
  | nil => rfl
  | cons w weights _ =>
      simp [stretch]
@[simp]
theorem unstretch_zero (weights : List ℕ) : unstretch weights 0 = 0 := by
  induction weights with
  | nil => rfl
  | cons w weights _ =>
      by_cases hw : w = 0
      · subst w
        simp [unstretch]
      · have hwpos : (0 : ℝ) < w := by exact_mod_cast Nat.pos_of_ne_zero hw
        simp [unstretch, hwpos.le]
@[simp]
theorem stretch_length (weights : List ℕ) :
    stretch weights weights.length = weights.sum := by
  induction weights with
  | nil => simp
  | cons w weights ih =>
      cases weights with
      | nil => simp [stretch]
      | cons v weights =>
          have hnot :
              ¬((↑((w :: v :: weights).length) : ℝ) ≤ 1) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_le_iff_nonpos_left,
              not_le]
            positivity
          calc
            stretch (w :: v :: weights) (w :: v :: weights).length =
                (w : ℝ) +
                  stretch (v :: weights)
                    ((w :: v :: weights).length - 1) := by
              rw [stretch, if_neg hnot]
            _ = (w : ℝ) +
                  stretch (v :: weights) (v :: weights).length := by
              congr 2
              simp
            _ = (w : ℝ) + (v :: weights).sum := by rw [ih]
            _ = (w :: v :: weights).sum := by
              push_cast
              simp
theorem unstretch_sum (weights : List ℕ) (h : Positive weights) :
    unstretch weights weights.sum = weights.length := by
  induction weights with
  | nil => simp
  | cons w weights ih =>
      by_cases htail : weights = []
      · subst weights
        have hw := h.head
        simp [unstretch, hw.ne']
      · have hsumpos : 0 < weights.sum :=
          List.sum_pos weights h.tail htail
        have hnot : ¬((↑(w + weights.sum) : ℝ) ≤ w) := by
          intro hle
          have hlt : (w : ℝ) < (w + weights.sum : ℕ) := by
            exact_mod_cast Nat.lt_add_of_pos_right hsumpos
          linarith
        simp only [List.sum_cons, List.length_cons, unstretch, hnot, if_false]
        rw [show (↑(w + weights.sum) : ℝ) - w = weights.sum by
          push_cast
          ring]
        rw [ih h.tail]
        push_cast
        ring
theorem continuous_stretch (weights : List ℕ) :
    Continuous (stretch weights) := by
  induction weights with
  | nil => exact continuous_const
  | cons w weights ih =>
      change Continuous (fun x : ℝ =>
        if x ≤ 1 then (w : ℝ) * x
        else (w : ℝ) + stretch weights (x - 1))
      apply Continuous.if_le
        (continuous_const.mul continuous_id)
        (continuous_const.add (ih.comp (continuous_id.sub continuous_const)))
        continuous_id continuous_const
      intro x hx
      simp only [id_eq] at hx
      subst x
      simp
theorem continuous_unstretch (weights : List ℕ) (h : Positive weights) :
    Continuous (unstretch weights) := by
  induction weights with
  | nil => exact continuous_const
  | cons w weights ih =>
      change Continuous (fun y : ℝ =>
        if y ≤ w then y / (w : ℝ)
        else 1 + unstretch weights (y - w))
      apply Continuous.if_le
        (continuous_id.div_const _)
        (continuous_const.add
          ((ih h.tail).comp (continuous_id.sub continuous_const)))
        continuous_id continuous_const
      intro y hy
      simp only [id_eq] at hy
      subst y
      have hw : (w : ℝ) ≠ 0 := by exact_mod_cast h.head.ne'
      change (w : ℝ) / w = 1 + unstretch weights ((w : ℝ) - w)
      rw [div_self hw, sub_self, unstretch_zero]
      norm_num
theorem stretch_nonneg {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 ≤ x) (hxlen : x ≤ weights.length) :
    0 ≤ stretch weights x := by
  induction weights generalizing x with
  | nil => simp
  | cons w weights ih =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        exact mul_nonneg (by exact_mod_cast h.head.le) hx0
      · rw [stretch, if_neg hx]
        have hx0' : 0 ≤ x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        exact add_nonneg (by positivity)
          (ih h.tail hx0' hxlen')
theorem stretch_le_sum {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 ≤ x) (hxlen : x ≤ weights.length) :
    stretch weights x ≤ weights.sum := by
  induction weights generalizing x with
  | nil => simp
  | cons w weights ih =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        have hw0 : (0 : ℝ) ≤ w := by positivity
        have hmul : (w : ℝ) * x ≤ w := by nlinarith
        rw [List.sum_cons, Nat.cast_add]
        exact hmul.trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · rw [stretch, if_neg hx]
        have hx0' : 0 ≤ x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        have htail := ih h.tail hx0' hxlen'
        rw [List.sum_cons, Nat.cast_add]
        linarith
theorem stretch_pos {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 < x) (hxlen : x ≤ weights.length) :
    0 < stretch weights x := by
  cases weights with
  | nil =>
      simp at hxlen
      linarith
  | cons w weights =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        exact mul_pos (by exact_mod_cast h.head) hx0
      · rw [stretch, if_neg hx]
        have hx0' : 0 ≤ x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        have htail :=
          stretch_nonneg h.tail hx0' hxlen'
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        linarith
theorem unstretch_nonneg {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 ≤ y) (hysum : y ≤ weights.sum) :
    0 ≤ unstretch weights y := by
  induction weights generalizing y with
  | nil => simp
  | cons w weights ih =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        exact div_nonneg hy0 (by exact_mod_cast h.head.le)
      · rw [unstretch, if_neg hy]
        have hy0' : 0 ≤ y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        exact add_nonneg (by norm_num) (ih h.tail hy0' hysum')
theorem unstretch_le_length {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 ≤ y) (hysum : y ≤ weights.sum) :
    unstretch weights y ≤ weights.length := by
  induction weights generalizing y with
  | nil => simp
  | cons w weights ih =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        have hdiv : y / (w : ℝ) ≤ 1 := (div_le_one hw).2 hy
        rw [List.length_cons]
        push_cast
        exact hdiv.trans (by
          have : (0 : ℝ) ≤ weights.length := by positivity
          linarith)
      · rw [unstretch, if_neg hy]
        have hy0' : 0 ≤ y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        have htail := ih h.tail hy0' hysum'
        rw [List.length_cons]
        push_cast
        linarith
theorem unstretch_pos {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 < y) (hysum : y ≤ weights.sum) :
    0 < unstretch weights y := by
  cases weights with
  | nil =>
      simp at hysum
      linarith
  | cons w weights =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        exact div_pos hy0 (by exact_mod_cast h.head)
      · rw [unstretch, if_neg hy]
        have hy0' : 0 ≤ y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        have htail :=
          unstretch_nonneg h.tail hy0' hysum'
        linarith
theorem unstretch_stretch {weights : List ℕ} (h : Positive weights)
    {x : ℝ} (hx0 : 0 ≤ x) (hxlen : x ≤ weights.length) :
    unstretch weights (stretch weights x) = x := by
  induction weights generalizing x with
  | nil =>
      simp at hxlen
      simp [show x = 0 by linarith]
  | cons w weights ih =>
      by_cases hx : x ≤ 1
      · rw [stretch, if_pos hx]
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        have hselect : (w : ℝ) * x ≤ w := by nlinarith
        rw [unstretch, if_pos hselect]
        exact (div_eq_iff hw.ne').2 (by ring)
      · rw [stretch, if_neg hx]
        have hx0' : 0 < x - 1 := by linarith
        have hxlen' : x - 1 ≤ weights.length := by
          rw [sub_le_iff_le_add]
          simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hxlen
        have hstretchPos : 0 < stretch weights (x - 1) :=
          stretch_pos h.tail hx0' hxlen'
        have hselect :
            ¬((w : ℝ) + stretch weights (x - 1) ≤ w) := by
          linarith
        rw [unstretch, if_neg hselect]
        have ih' := ih h.tail hx0'.le hxlen'
        rw [show (w : ℝ) + stretch weights (x - 1) - w =
          stretch weights (x - 1) by ring]
        rw [ih']
        ring
theorem stretch_unstretch {weights : List ℕ} (h : Positive weights)
    {y : ℝ} (hy0 : 0 ≤ y) (hysum : y ≤ weights.sum) :
    stretch weights (unstretch weights y) = y := by
  induction weights generalizing y with
  | nil =>
      simp at hysum
      simp [show y = 0 by linarith]
  | cons w weights ih =>
      by_cases hy : y ≤ w
      · rw [unstretch, if_pos hy]
        have hw : (0 : ℝ) < w := by exact_mod_cast h.head
        have hselect : y / (w : ℝ) ≤ 1 := (div_le_one hw).2 hy
        rw [stretch, if_pos hselect]
        exact (mul_div_cancel₀ y hw.ne')
      · rw [unstretch, if_neg hy]
        have hy0' : 0 < y - w := by linarith
        have hysum' : y - w ≤ weights.sum := by
          rw [sub_le_iff_le_add]
          simpa only [List.sum_cons, Nat.cast_add, add_comm] using hysum
        have hunstretchPos : 0 < unstretch weights (y - w) :=
          unstretch_pos h.tail hy0' hysum'
        have hselect :
            ¬(1 + unstretch weights (y - w) ≤ 1) := by
          linarith
        rw [stretch, if_neg hselect]
        have ih' := ih h.tail hy0'.le hysum'
        rw [show 1 + unstretch weights (y - w) - 1 =
          unstretch weights (y - w) by ring]
        rw [ih']
        ring
noncomputable def intervalHomeomorph (weights : List ℕ) (h : Positive weights) :
    Set.Icc (0 : ℝ) (0 + weights.length) ≃ₜ
      Set.Icc (0 : ℝ) (0 + weights.sum) where
  toFun x :=
    ⟨stretch weights x,
      stretch_nonneg h x.property.1 (by simpa using x.property.2),
      by
        simpa using
          stretch_le_sum h x.property.1 (by simpa using x.property.2)⟩
  invFun y :=
    ⟨unstretch weights y,
      unstretch_nonneg h y.property.1 (by simpa using y.property.2),
      by
        simpa using
          unstretch_le_length h y.property.1 (by simpa using y.property.2)⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact unstretch_stretch h x.property.1 (by simpa using x.property.2)
  right_inv := by
    intro y
    apply Subtype.ext
    exact stretch_unstretch h y.property.1 (by simpa using y.property.2)
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (continuous_stretch weights).comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (continuous_unstretch weights h).comp continuous_subtype_val
@[simp]
theorem intervalHomeomorph_apply_val (weights : List ℕ) (h : Positive weights)
    (x : Set.Icc (0 : ℝ) (0 + weights.length)) :
    (intervalHomeomorph weights h x).val = stretch weights x :=
  rfl
@[simp]
theorem intervalHomeomorph_zero (weights : List ℕ) (h : Positive weights) :
    intervalHomeomorph weights h
        ⟨0, by simp⟩ =
      (⟨0, by constructor <;> positivity⟩ :
        Set.Icc (0 : ℝ) (0 + weights.sum)) := by
  apply Subtype.ext
  exact stretch_zero weights
theorem intervalHomeomorph_length (weights : List ℕ) (h : Positive weights) :
    intervalHomeomorph weights h
        ⟨0 + weights.length, by simp⟩ =
      (⟨0 + weights.sum, ⟨by positivity, le_rfl⟩⟩ :
        Set.Icc (0 : ℝ) (0 + weights.sum)) := by
  apply Subtype.ext
  rw [intervalHomeomorph_apply_val]
  simpa only [zero_add] using stretch_length weights
theorem intervalHomeomorph_endpointIdent_iff
    (weights : List ℕ) (h : Positive weights)
    [Fact (0 < (weights.length : ℝ))]
    [Fact (0 < (weights.sum : ℝ))]
    (x y : Set.Icc (0 : ℝ) (0 + weights.length)) :
    AddCircle.EndpointIdent (weights.length : ℝ) 0 x y ↔
      AddCircle.EndpointIdent (weights.sum : ℝ) 0
        (intervalHomeomorph weights h x)
        (intervalHomeomorph weights h y) := by
  constructor
  · intro hxy
    cases hxy
    rw [intervalHomeomorph_zero, intervalHomeomorph_length]
    exact AddCircle.EndpointIdent.mk
  · intro hxy
    generalize hximage :
      intervalHomeomorph weights h x = ximage at hxy
    generalize hyimage :
      intervalHomeomorph weights h y = yimage at hxy
    cases hxy
    have hx :
        x = (⟨0, by simp⟩ :
          Set.Icc (0 : ℝ) (0 + weights.length)) := by
      apply (intervalHomeomorph weights h).injective
      rw [hximage, intervalHomeomorph_zero]
    have hy :
        y = (⟨0 + weights.length, by simp⟩ :
          Set.Icc (0 : ℝ) (0 + weights.length)) := by
      apply (intervalHomeomorph weights h).injective
      rw [hyimage, intervalHomeomorph_length]
    subst x
    subst y
    exact AddCircle.EndpointIdent.mk
noncomputable def endpointQuotHomeomorph
    (weights : List ℕ) (h : Positive weights)
    [Fact (0 < (weights.length : ℝ))]
    [Fact (0 < (weights.sum : ℝ))] :
    Quot (AddCircle.EndpointIdent (weights.length : ℝ) 0) ≃ₜ
      Quot (AddCircle.EndpointIdent (weights.sum : ℝ) 0) where
  toFun :=
    Quot.lift
      (fun x => Quot.mk _ (intervalHomeomorph weights h x))
      fun x y hxy =>
        Quot.sound ((intervalHomeomorph_endpointIdent_iff weights h x y).mp hxy)
  invFun :=
    Quot.lift
      (fun y => Quot.mk _ ((intervalHomeomorph weights h).symm y))
      fun x y hxy => by
        apply Quot.sound
        apply (intervalHomeomorph_endpointIdent_iff weights h _ _).mpr
        simpa only [Homeomorph.apply_symm_apply] using hxy
  left_inv := by
    intro q
    induction q using Quot.inductionOn
    simp
  right_inv := by
    intro q
    induction q using Quot.inductionOn
    simp
  continuous_toFun :=
    continuous_quot_lift
      (fun x y hxy =>
        Quot.sound ((intervalHomeomorph_endpointIdent_iff weights h x y).mp hxy))
      (continuous_quot_mk.comp (intervalHomeomorph weights h).continuous)
  continuous_invFun :=
    continuous_quot_lift
      (fun x y hxy => by
        apply Quot.sound
        apply (intervalHomeomorph_endpointIdent_iff weights h _ _).mpr
        simpa only [Homeomorph.apply_symm_apply] using hxy)
      (continuous_quot_mk.comp (intervalHomeomorph weights h).symm.continuous)
noncomputable def addCircleHomeomorph
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ []) :
    AddCircle (weights.length : ℝ) ≃ₜ AddCircle (weights.sum : ℝ) := by
  letI : Fact (0 < (weights.length : ℝ)) :=
    ⟨by exact_mod_cast List.length_pos_of_ne_nil hne⟩
  letI : Fact (0 < (weights.sum : ℝ)) :=
    ⟨by exact_mod_cast List.sum_pos weights h hne⟩
  exact
    (AddCircle.homeoIccQuot (weights.length : ℝ) 0).trans
      ((endpointQuotHomeomorph weights h).trans
        (AddCircle.homeoIccQuot (weights.sum : ℝ) 0).symm)
noncomputable def circleHomeomorph
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ []) :
    Circle ≃ₜ Circle := by
  have hlength : (weights.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
  have hsum : (weights.sum : ℝ) ≠ 0 := by
    exact_mod_cast (List.sum_pos weights h hne).ne'
  exact
    (AddCircle.homeomorphCircle hlength).symm |>.trans
      ((addCircleHomeomorph weights h hne).trans
        (AddCircle.homeomorphCircle hsum))
theorem addCircleHomeomorph_apply_of_mem_Ico
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (x : ℝ) (hx : x ∈ Set.Ico 0 (weights.length : ℝ)) :
    addCircleHomeomorph weights h hne
        (x : AddCircle (weights.length : ℝ)) =
      (stretch weights x : AddCircle (weights.sum : ℝ)) := by
  letI : Fact (0 < (weights.length : ℝ)) :=
    ⟨by exact_mod_cast List.length_pos_of_ne_nil hne⟩
  letI : Fact (0 < (weights.sum : ℝ)) :=
    ⟨by exact_mod_cast List.sum_pos weights h hne⟩
  unfold addCircleHomeomorph
  simp only [Homeomorph.trans_apply]
  have hsource :
      (AddCircle.homeoIccQuot (weights.length : ℝ) 0)
          (x : AddCircle (weights.length : ℝ)) =
        Quot.mk _ ⟨x, hx.1, by simpa using hx.2.le⟩ := by
    change Quot.mk _
      (Set.inclusion Set.Ico_subset_Icc_self
        (AddCircle.equivIco (weights.length : ℝ) 0
          (x : AddCircle (weights.length : ℝ)))) = _
    rw [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe]
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    exact (toIcoMod_eq_self (Fact.out : 0 < (weights.length : ℝ))).2
      (by simpa only [zero_add] using hx)
  rw [hsource]
  rfl
theorem circleHomeomorph_exp_of_mem_Ico
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (x : ℝ) (hx : x ∈ Set.Ico 0 (weights.length : ℝ)) :
    circleHomeomorph weights h hne
        (Circle.exp (2 * Real.pi / weights.length * x)) =
      Circle.exp (2 * Real.pi / weights.sum * stretch weights x) := by
  have hlength : (weights.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
  have hsum : (weights.sum : ℝ) ≠ 0 := by
    exact_mod_cast (List.sum_pos weights h hne).ne'
  rw [show Circle.exp (2 * Real.pi / weights.length * x) =
      AddCircle.homeomorphCircle hlength
        (x : AddCircle (weights.length : ℝ)) by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]]
  unfold circleHomeomorph
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rw [addCircleHomeomorph_apply_of_mem_Ico weights h hne x hx]
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
theorem stretch_index_add
    (weights : List ℕ) (i : Fin weights.length) (t : unitInterval) :
    stretch weights ((i : ℝ) + t) =
      (weights.take i).sum + weights.get i * (t : ℝ) := by
  induction weights with
  | nil => exact Fin.elim0 i
  | cons w weights ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.cast_zero, zero_add, List.take_zero,
          List.sum_nil, List.get_cons_zero]
        rw [stretch, if_pos t.property.2]
      · by_cases hboundary :
          ((Fin.succ j : ℕ) : ℝ) + (t : ℝ) ≤ 1
        · have hjval : j.val = 0 := by
            have ht : (0 : ℝ) ≤ t := t.property.1
            have hjle : (j : ℝ) ≤ 0 := by
              change ((j.val + 1 : ℕ) : ℝ) + (t : ℝ) ≤ 1 at hboundary
              push_cast at hboundary
              linarith
            have hjleNat : j.val ≤ 0 := by exact_mod_cast hjle
            omega
          have ht0 : (t : ℝ) = 0 := by
            apply le_antisymm
            · simpa [Fin.succ, hjval] using hboundary
            · exact t.property.1
          rw [stretch, if_pos hboundary]
          simp [List.take_succ_cons, hjval, ht0]
        · rw [stretch, if_neg hboundary]
          have harg :
              (((Fin.succ j : ℕ) : ℝ) + (t : ℝ) - 1) =
                (j : ℝ) + t := by
            change ((j.val + 1 : ℕ) : ℝ) + (t : ℝ) - 1 =
              (j.val : ℝ) + t
            push_cast
            ring
          rw [harg, ih]
          simp [List.take_succ_cons]
          ring
theorem circleHomeomorph_exp_index_add
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (i : Fin weights.length) (t : unitInterval)
    (hnotLastEndpoint :
      ((i : ℝ) + (t : ℝ)) < weights.length) :
    circleHomeomorph weights h hne
        (Circle.exp
          (2 * Real.pi / weights.length * ((i : ℝ) + (t : ℝ)))) =
      Circle.exp
        (2 * Real.pi / weights.sum *
          ((weights.take i).sum + weights.get i * (t : ℝ))) := by
  rw [circleHomeomorph_exp_of_mem_Ico weights h hne]
  · rw [stretch_index_add]
  · exact
      ⟨add_nonneg (Nat.cast_nonneg _) t.property.1,
        hnotLastEndpoint⟩
theorem circleHomeomorph_exp_index_add'
    (weights : List ℕ) (h : Positive weights) (hne : weights ≠ [])
    (i : Fin weights.length) (t : unitInterval) :
    circleHomeomorph weights h hne
        (Circle.exp
          (2 * Real.pi / weights.length * ((i : ℝ) + (t : ℝ)))) =
      Circle.exp
        (2 * Real.pi / weights.sum *
          ((weights.take i).sum + weights.get i * (t : ℝ))) := by
  by_cases hnotLastEndpoint :
      ((i : ℝ) + (t : ℝ)) < weights.length
  · exact circleHomeomorph_exp_index_add weights h hne i t hnotLastEndpoint
  · have hle :
        ((i : ℝ) + (t : ℝ)) ≤ weights.length := by
      have hi : ((i : ℝ) + 1) ≤ weights.length := by
        exact_mod_cast i.isLt
      linarith [t.property.2]
    have hend :
        ((i : ℝ) + (t : ℝ)) = weights.length :=
      le_antisymm hle (le_of_not_gt hnotLastEndpoint)
    have hpref :
        ((weights.take i).sum : ℝ) +
            weights.get i * (t : ℝ) = weights.sum := by
      rw [← stretch_index_add weights i t, hend, stretch_length]
    have hsource :
        Circle.exp
            (2 * Real.pi / weights.length * (weights.length : ℝ)) =
          Circle.exp 0 := by
      apply Circle.exp_eq_exp.mpr
      refine ⟨1, ?_⟩
      have hlength : (weights.length : ℝ) ≠ 0 := by
        exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
      field_simp [hlength]
      all_goals ring
    have htarget :
        Circle.exp
            (2 * Real.pi / weights.sum * (weights.sum : ℝ)) =
          Circle.exp 0 := by
      apply Circle.exp_eq_exp.mpr
      refine ⟨1, ?_⟩
      have hsum : (weights.sum : ℝ) ≠ 0 := by
        exact_mod_cast (List.sum_pos weights h hne).ne'
      field_simp [hsum]
      all_goals ring
    have hzero :
        circleHomeomorph weights h hne (Circle.exp 0) =
          Circle.exp 0 := by
      simpa only [mul_zero, stretch_zero] using
        circleHomeomorph_exp_of_mem_Ico weights h hne 0
          ⟨le_rfl, by
            exact_mod_cast List.length_pos_of_ne_nil hne⟩
    rw [hend, hpref, hsource, htarget, hzero]
end WeightedCircle
end LeanEval.Topology.ClassificationOfSurfaces
end

/- ClassificationOfSurfaces.DiskSquare -/
section
namespace LeanEval.Topology.ClassificationOfSurfaces
open Complex
open Metric Bornology Filter Set
open scoped Topology
namespace DiskSquare
def maxAbs (z : ℂ) : ℝ :=
  max |z.re| |z.im|
@[simp]
theorem maxAbs_zero : maxAbs 0 = 0 := by
  simp [maxAbs]
theorem maxAbs_nonneg (z : ℂ) : 0 ≤ maxAbs z :=
  le_max_of_le_left (abs_nonneg z.re)
theorem abs_re_le_maxAbs (z : ℂ) : |z.re| ≤ maxAbs z :=
  le_max_left _ _
theorem abs_im_le_maxAbs (z : ℂ) : |z.im| ≤ maxAbs z :=
  le_max_right _ _
theorem maxAbs_eq_zero_iff {z : ℂ} : maxAbs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply Complex.ext
    · have hre : |z.re| = 0 :=
        le_antisymm (abs_re_le_maxAbs z |>.trans_eq h) (abs_nonneg _)
      simpa using abs_eq_zero.mp hre
    · have him : |z.im| = 0 :=
        le_antisymm (abs_im_le_maxAbs z |>.trans_eq h) (abs_nonneg _)
      simpa using abs_eq_zero.mp him
  · rintro rfl
    exact maxAbs_zero
theorem maxAbs_pos {z : ℂ} (hz : z ≠ 0) : 0 < maxAbs z :=
  (maxAbs_nonneg z).lt_of_ne fun h ↦ hz ((maxAbs_eq_zero_iff.mp h.symm))
theorem maxAbs_le_norm (z : ℂ) : maxAbs z ≤ ‖z‖ := by
  apply max_le
  · exact abs_re_le_norm z
  · exact abs_im_le_norm z
theorem maxAbs_smul_of_nonneg (c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    maxAbs (c • z) = c * maxAbs z := by
  simp only [maxAbs, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    abs_mul, abs_of_nonneg hc]
  by_cases h : |z.re| ≤ |z.im|
  · rw [max_eq_right h,
      max_eq_right (mul_le_mul_of_nonneg_left h hc)]
  · have h' : |z.im| ≤ |z.re| := le_of_not_ge h
    rw [max_eq_left h',
      max_eq_left (mul_le_mul_of_nonneg_left h' hc)]
theorem maxAbs_add_le (z w : ℂ) :
    maxAbs (z + w) ≤ maxAbs z + maxAbs w := by
  apply max_le
  · change |z.re + w.re| ≤ maxAbs z + maxAbs w
    exact (abs_add_le _ _).trans
      (add_le_add (abs_re_le_maxAbs z) (abs_re_le_maxAbs w))
  · change |z.im + w.im| ≤ maxAbs z + maxAbs w
    exact (abs_add_le _ _).trans
      (add_le_add (abs_im_le_maxAbs z) (abs_im_le_maxAbs w))
theorem maxAbs_div_of_pos (z : ℂ) {r : ℝ} (hr : 0 < r) :
    maxAbs (z / r) = maxAbs z / r := by
  simp only [maxAbs, Complex.div_ofReal_re, Complex.div_ofReal_im,
    abs_div, abs_of_pos hr, max_div_div_right hr.le]
theorem norm_le_sqrtTwo_mul_maxAbs (z : ℂ) :
    ‖z‖ ≤ Real.sqrt 2 * maxAbs z := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (maxAbs_nonneg _))]
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow]
  have hre := abs_re_le_maxAbs z
  have him := abs_im_le_maxAbs z
  have hreSq : z.re ^ 2 ≤ maxAbs z ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) (maxAbs_nonneg z)).2 hre
  have himSq : z.im ^ 2 ≤ maxAbs z ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg z.im) (maxAbs_nonneg z)).2 him
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith
def square : Set ℂ :=
  {z | maxAbs z ≤ 1}
def boundary : Set ℂ :=
  {z | maxAbs z = 1}
theorem continuous_maxAbs : Continuous maxAbs := by
  unfold maxAbs
  exact (Complex.continuous_re.abs.max Complex.continuous_im.abs)
theorem isClosed_square : IsClosed square := by
  exact isClosed_le continuous_maxAbs continuous_const
theorem zero_mem_square : (0 : ℂ) ∈ square := by
  simp [square]
theorem ball_zero_one_subset_square :
    Metric.ball (0 : ℂ) 1 ⊆ square := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (maxAbs_le_norm z).trans hz.le
theorem square_mem_nhds_zero : square ∈ nhds (0 : ℂ) :=
  Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one)
    ball_zero_one_subset_square
theorem convex_square : Convex ℝ square := by
  intro x hx y hy a b ha hb hab
  change maxAbs x ≤ 1 at hx
  change maxAbs y ≤ 1 at hy
  change maxAbs (a • x + b • y) ≤ 1
  calc
    maxAbs (a • x + b • y) ≤ maxAbs (a • x) + maxAbs (b • y) :=
      maxAbs_add_le _ _
    _ = a * maxAbs x + b * maxAbs y := by
      rw [maxAbs_smul_of_nonneg a ha, maxAbs_smul_of_nonneg b hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith
theorem isBounded_square : IsBounded square := by
  apply Metric.isBounded_iff_subset_closedBall 0 |>.2
  refine ⟨Real.sqrt 2, ?_⟩
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_sqrtTwo_mul_maxAbs z).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg 2) hz)
theorem interior_square_nonempty : (interior square).Nonempty := by
  refine ⟨0, ?_⟩
  exact mem_interior_iff_mem_nhds.mpr square_mem_nhds_zero
theorem interior_square :
    interior square = {z | maxAbs z < 1} := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hnot
    have hzMem : z ∈ square :=
      (interior_subset : interior square ⊆ square) hz
    have hzSquare : maxAbs z ≤ 1 := hzMem
    have hEq : maxAbs z = 1 :=
      le_antisymm hzSquare (le_of_not_gt hnot)
    have hscale : ∀ ε : ℝ, 0 < ε →
        (1 + ε) • z ∉ square := by
      intro ε hε
      change ¬maxAbs ((1 + ε) • z) ≤ 1
      have hpos : 0 ≤ 1 + ε := by linarith
      rw [maxAbs_smul_of_nonneg (1 + ε) hpos, hEq]
      linarith
    have hopen : square ∈ nhds z :=
      mem_interior_iff_mem_nhds.mp hz
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp hopen
    let δ : ℝ := min (ε / (2 * ‖z‖)) (1 / 2)
    have hzNorm : 0 < ‖z‖ := by
      have hz0 : z ≠ 0 := by
        intro hz
        subst z
        simp at hEq
      exact norm_pos_iff.mpr hz0
    have hδ : 0 < δ := by
      exact lt_min (div_pos hε (by positivity)) (by norm_num)
    have hdist : dist ((1 + δ) • z) z < ε := by
      rw [dist_eq, add_smul, one_smul,
        show z + δ • z - z = δ • z by abel, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ]
      have hδle : δ ≤ ε / (2 * ‖z‖) := min_le_left _ _
      have hnorm : δ * ‖z‖ ≤ ε / 2 := by
        calc
          δ * ‖z‖ ≤ (ε / (2 * ‖z‖)) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hδle (norm_nonneg _)
          _ = ε / 2 := by field_simp
      linarith
    exact hscale δ hδ (hball hdist)
  · intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    have hpre :
        {w : ℂ | maxAbs w < 1} ∈ nhds z :=
      (isOpen_lt continuous_maxAbs continuous_const).mem_nhds hz
    exact Filter.mem_of_superset hpre fun w hw ↦ by
      change maxAbs w ≤ 1
      exact hw.le
theorem frontier_square :
    frontier square = boundary := by
  rw [frontier, isClosed_square.closure_eq, interior_square]
  ext z
  simp only [square, boundary, Set.mem_sdiff, Set.mem_setOf_eq, not_lt]
  constructor
  · exact fun h ↦ le_antisymm h.1 h.2
  · intro h
    exact ⟨h.le, h.ge⟩
noncomputable def radialToBoundary (z : ℂ) (_hz : z ≠ 0) : ℂ :=
  z / maxAbs z
theorem radialToBoundary_maxAbs (z : ℂ) (hz : z ≠ 0) :
    maxAbs (radialToBoundary z hz) = 1 := by
  have hm : 0 < maxAbs z := maxAbs_pos hz
  unfold radialToBoundary
  rw [maxAbs_div_of_pos z hm]
  exact div_self hm.ne'
noncomputable def circleBoundaryHomeomorph : Circle ≃ₜ boundary where
  toFun z := ⟨radialToBoundary z z.coe_ne_zero,
    radialToBoundary_maxAbs z z.coe_ne_zero⟩
  invFun z :=
    ⟨z.1 / ‖z.1‖, by
      have hz0 : z.1 ≠ 0 := by
        intro h
        have := z.2
        simp [boundary, h, maxAbs] at this
      have hnorm : ‖z.1 / (‖z.1‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr hz0)]
      simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hnorm⟩
  left_inv := by
    intro z
    apply Circle.ext
    change
      (radialToBoundary (z : ℂ) z.coe_ne_zero) /
          ‖radialToBoundary (z : ℂ) z.coe_ne_zero‖ =
        z
    have hm : 0 < maxAbs (z : ℂ) := maxAbs_pos z.coe_ne_zero
    have hnorm :
        ‖radialToBoundary (z : ℂ) z.coe_ne_zero‖ =
          1 / maxAbs (z : ℂ) := by
      rw [radialToBoundary, norm_div, norm_real, Real.norm_eq_abs,
        abs_of_pos hm, z.norm_coe]
    rw [hnorm, radialToBoundary]
    push_cast
    field_simp [hm.ne']
  right_inv := by
    intro z
    apply Subtype.ext
    have hz0 : z.1 ≠ 0 := by
      intro hz
      have := z.2
      simp [boundary, hz, maxAbs] at this
    have hn : 0 < ‖z.1‖ := norm_pos_iff.mpr hz0
    have hm : maxAbs z.1 = 1 := z.2
    change
      (z.1 / (‖z.1‖ : ℂ)) /
          (maxAbs (z.1 / (‖z.1‖ : ℂ)) : ℂ) =
        z.1
    have hmax :
        maxAbs (z.1 / ‖z.1‖) = 1 / ‖z.1‖ := by
      rw [maxAbs_div_of_pos z.1 hn, hm]
    rw [hmax]
    push_cast
    field_simp [hn.ne']
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : Circle ↦ (z : ℂ) / maxAbs (z : ℂ))
    exact continuous_subtype_val.div₀
      (Complex.continuous_ofReal.comp
        (continuous_maxAbs.comp continuous_subtype_val))
      fun z ↦ Complex.ofReal_ne_zero.mpr
        (maxAbs_pos (Circle.coe_ne_zero z)).ne'
  continuous_invFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : boundary ↦ z.1 / ‖z.1‖)
    exact continuous_subtype_val.div₀
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      fun z ↦ Complex.ofReal_ne_zero.mpr <| by
        intro h
        have hz0 : z.1 = 0 := norm_eq_zero.mp h
        have := z.2
        simp [boundary, hz0, maxAbs] at this
theorem circleBoundaryHomeomorph_val (z : Circle) :
    (circleBoundaryHomeomorph z).1 =
      radialToBoundary z z.coe_ne_zero :=
  rfl
theorem exists_squareAmbientHomeomorph :
    ∃ h : ℂ ≃ₜ ℂ,
      h '' square = Metric.closedBall 0 1 ∧
      h '' boundary = Metric.sphere 0 1 := by
  obtain ⟨h, _hinterior, hclosure, hfrontier⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      convex_square interior_square_nonempty isBounded_square
  refine ⟨h, ?_, ?_⟩
  · simpa only [isClosed_square.closure_eq] using hclosure
  · simpa only [frontier_square] using hfrontier
noncomputable def squareAmbientHomeomorph : ℂ ≃ₜ ℂ :=
  Classical.choose exists_squareAmbientHomeomorph
theorem squareAmbientHomeomorph_image_square :
    squareAmbientHomeomorph '' square = Metric.closedBall 0 1 :=
  (Classical.choose_spec exists_squareAmbientHomeomorph).1
theorem squareAmbientHomeomorph_image_boundary :
    squareAmbientHomeomorph '' boundary = Metric.sphere 0 1 :=
  (Classical.choose_spec exists_squareAmbientHomeomorph).2
noncomputable def squareCellHomeomorph (n : ℕ) :
    square ≃ₜ PolygonCell n where
  toFun z :=
    ⟨squareAmbientHomeomorph z.1, by
      rw [← squareAmbientHomeomorph_image_square]
      exact ⟨z.1, z.2, rfl⟩⟩
  invFun z :=
    ⟨squareAmbientHomeomorph.symm z.val, by
      have hz :
          squareAmbientHomeomorph
              (squareAmbientHomeomorph.symm z.val) ∈
            squareAmbientHomeomorph '' square := by
        rw [squareAmbientHomeomorph_image_square]
        simpa using z.property
      rcases hz with ⟨w, hw, heq⟩
      exact squareAmbientHomeomorph.injective heq.symm ▸ hw⟩
  left_inv := by
    intro z
    apply Subtype.ext
    exact squareAmbientHomeomorph.symm_apply_apply z.1
  right_inv := by
    intro z
    apply PolygonCell.ext
    exact squareAmbientHomeomorph.apply_symm_apply z.val
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.symm.continuous.comp PolygonCell.continuous_val
noncomputable def boundaryCircleHomeomorph :
    boundary ≃ₜ Circle where
  toFun z :=
    ⟨squareAmbientHomeomorph z.1, by
      change squareAmbientHomeomorph z.1 ∈ Metric.sphere 0 1
      rw [← squareAmbientHomeomorph_image_boundary]
      exact ⟨z.1, z.2, rfl⟩⟩
  invFun z :=
    ⟨squareAmbientHomeomorph.symm z, by
      have hz :
          squareAmbientHomeomorph (squareAmbientHomeomorph.symm z) ∈
            squareAmbientHomeomorph '' boundary := by
        rw [squareAmbientHomeomorph_image_boundary]
        simpa only [Metric.mem_sphere,dist_zero_right,Homeomorph.apply_symm_apply] using Circle.norm_coe z
      rcases hz with ⟨w, hw, heq⟩
      exact squareAmbientHomeomorph.injective heq.symm ▸ hw⟩
  left_inv := by
    intro z
    apply Subtype.ext
    exact squareAmbientHomeomorph.symm_apply_apply z.1
  right_inv := by
    intro z
    apply Circle.ext
    exact squareAmbientHomeomorph.apply_symm_apply z
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact squareAmbientHomeomorph.symm.continuous.comp continuous_subtype_val
def boundaryInclusion : C(boundary, square) where
  toFun z := ⟨z.1, z.2.le⟩
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
theorem squareCellHomeomorph_boundary (n : ℕ) (z : boundary) :
    squareCellHomeomorph n (boundaryInclusion z) =
      PolygonCell.ofCircle n (boundaryCircleHomeomorph z) := by
  apply PolygonCell.ext
  rfl
noncomputable def cellSquareHomeomorph {n : ℕ}
    (b : Circle ≃ₜ boundary) :
    PolygonCell n ≃ₜ square :=
  (PolygonCell.radialHomeomorph
      (b.trans boundaryCircleHomeomorph)).trans
    (squareCellHomeomorph n).symm
theorem cellSquareHomeomorph_ofCircle {n : ℕ}
    (b : Circle ≃ₜ boundary) (z : Circle) :
    cellSquareHomeomorph b (PolygonCell.ofCircle n z) =
      boundaryInclusion (b z) := by
  apply (squareCellHomeomorph n).injective
  rw [cellSquareHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, PolygonCell.radialHomeomorph_ofCircle,
    squareCellHomeomorph_boundary]
  rfl
def finalSideWeights (l : ℕ) : List ℕ :=
  List.replicate l 3 ++ [l]
def firstSideWeights (r : ℕ) : List ℕ :=
  r :: List.replicate r 3
theorem finalSideWeights_length (l : ℕ) :
    (finalSideWeights l).length = l + 1 := by
  simp [finalSideWeights]
theorem firstSideWeights_length (r : ℕ) :
    (firstSideWeights r).length = r + 1 := by
  simp [firstSideWeights]
@[simp]
theorem finalSideWeights_sum (l : ℕ) :
    (finalSideWeights l).sum = 4 * l := by
  simp [finalSideWeights]
  omega
@[simp]
theorem firstSideWeights_sum (r : ℕ) :
    (firstSideWeights r).sum = 4 * r := by
  simp [firstSideWeights]
  omega
theorem finalSideWeights_positive {l : ℕ} (hl : 0 < l) :
    WeightedCircle.Positive (finalSideWeights l) := by
  intro w hw
  simp only [finalSideWeights, List.mem_append, List.mem_replicate,
    List.mem_singleton] at hw
  rcases hw with ⟨_hl, rfl⟩ | rfl <;> omega
theorem firstSideWeights_positive {r : ℕ} (hr : 0 < r) :
    WeightedCircle.Positive (firstSideWeights r) := by
  intro w hw
  simp only [firstSideWeights, List.mem_cons, List.mem_replicate] at hw
  rcases hw with rfl | ⟨_hr, rfl⟩ <;> omega
theorem finalSideWeights_ne_nil {l : ℕ} (_hl : 0 < l) :
    finalSideWeights l ≠ [] := by
  simpa only [List.ne_nil_iff_length_pos, finalSideWeights_length] using
    Nat.succ_pos l
theorem firstSideWeights_ne_nil {r : ℕ} (_hr : 0 < r) :
    firstSideWeights r ≠ [] := by
  simp [firstSideWeights]
noncomputable def quarterRotation : Circle ≃ₜ Circle :=
  Homeomorph.mulLeft (Circle.exp (Real.pi / 4))
noncomputable def finalSideBoundaryHomeomorph (l : ℕ) (hl : 0 < l) :
    Circle ≃ₜ boundary :=
  (WeightedCircle.circleHomeomorph
      (finalSideWeights l) (finalSideWeights_positive hl)
      (finalSideWeights_ne_nil hl)).trans
    (quarterRotation.trans circleBoundaryHomeomorph)
noncomputable def firstSideBoundaryHomeomorph (r : ℕ) (hr : 0 < r) :
    Circle ≃ₜ boundary :=
  (WeightedCircle.circleHomeomorph
      (firstSideWeights r) (firstSideWeights_positive hr)
      (firstSideWeights_ne_nil hr)).trans
    ((Homeomorph.inv Circle).trans
      (quarterRotation.trans circleBoundaryHomeomorph))
theorem abs_sin_le_cos_of_mem_Icc
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    |Real.sin θ| ≤ Real.cos θ := by
  have hquarter : Real.pi / 4 ≤ Real.pi / 2 := by
    linarith [Real.pi_pos]
  have hhalf : -(Real.pi / 2) ≤ -(Real.pi / 4) := by
    linarith [Real.pi_pos]
  by_cases hnonneg : 0 ≤ θ
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      hnonneg (hθ.2.trans (by linarith [Real.pi_pos])))]
    rw [← Real.sin_pi_div_two_sub]
    have horder : θ ≤ Real.pi / 2 - θ := by
      linear_combination 2 * hθ.2
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · exact horder
  · have hθnonpos : θ ≤ 0 := le_of_not_ge hnonneg
    have hsinNonpos : Real.sin θ ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hθnonpos
        (by linarith [hθ.1, Real.pi_pos])
    have hsin :
        |Real.sin θ| = Real.sin (-θ) := by
      rw [Real.sin_neg, abs_of_nonpos hsinNonpos]
    rw [hsin, ← Real.cos_neg θ]
    rw [← Real.sin_pi_div_two_sub]
    have hnegLe : -θ ≤ Real.pi / 4 := by
      linarith [hθ.1]
    have horder : -θ ≤ Real.pi / 2 - (-θ) := by
      linear_combination 2 * hnegLe
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · exact horder
theorem radialToBoundary_re_eq_one_of_angle
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    (radialToBoundary (Circle.exp θ) (Circle.exp θ).coe_ne_zero).re = 1 := by
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩
  have hmax :
      maxAbs (Circle.exp θ : ℂ) = Real.cos θ := by
    simp only [maxAbs, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, abs_of_nonneg hcos]
    exact max_eq_left (abs_sin_le_cos_of_mem_Icc hθ)
  have hcosPos : 0 < Real.cos θ := by
    have hsqrt : 0 < Real.sqrt 2 / 2 := by positivity
    have hcosQuarter : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 :=
      Real.cos_pi_div_four
    by_cases hθnonneg : 0 ≤ θ
    · have hle : θ ≤ Real.pi / 4 := hθ.2
      exact (hcosQuarter ▸ hsqrt).trans_le
        (Real.cos_le_cos_of_nonneg_of_le_pi hθnonneg
          (by linarith [Real.pi_pos]) hle)
    · have hneg : 0 ≤ -θ := by linarith
      have hle : -θ ≤ Real.pi / 4 := by linarith [hθ.1]
      rw [← Real.cos_neg θ]
      exact (hcosQuarter ▸ hsqrt).trans_le
        (Real.cos_le_cos_of_nonneg_of_le_pi hneg
          (by linarith [Real.pi_pos]) hle)
  unfold radialToBoundary
  rw [Complex.div_ofReal_re, hmax]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact div_self hcosPos.ne'
theorem finalSideWeights_take_last (l : ℕ) :
    (finalSideWeights l).take l = List.replicate l 3 := by
  simp [finalSideWeights]
theorem finalSideWeights_get_last (l : ℕ) :
    (finalSideWeights l).get
        ⟨l, by simp only [finalSideWeights_length]; omega⟩ = l := by
  simp [finalSideWeights]
theorem firstSideWeights_get_zero (r : ℕ) :
    (firstSideWeights r).get
        ⟨0, by simp only [firstSideWeights_length]; omega⟩ = r := by
  simp [firstSideWeights]
theorem finalSideWeightedCircle_apply
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    WeightedCircle.circleHomeomorph
        (finalSideWeights l) (finalSideWeights_positive hl)
        (finalSideWeights_ne_nil hl)
        (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)) =
      Circle.exp
        (2 * Real.pi / (4 * l) *
          (3 * l + l * (t : ℝ))) := by
  let i :
      Fin (finalSideWeights l).length :=
    ⟨l, by simp only [finalSideWeights_length]; omega⟩
  have h :=
    WeightedCircle.circleHomeomorph_exp_index_add'
      (finalSideWeights l) (finalSideWeights_positive hl)
      (finalSideWeights_ne_nil hl) i t
  rw [show PolygonCell.sideAngle (Fin.last l) t =
      2 * Real.pi / (finalSideWeights l).length *
        ((i : ℝ) + (t : ℝ)) by
    unfold PolygonCell.sideAngle
    simp only [Fin.val_last, i, finalSideWeights_length]
    ring]
  rw [h]
  congr 1
  simp only [finalSideWeights_sum, finalSideWeights_get_last,
    i, finalSideWeights_take_last, List.sum_replicate,
    nsmul_eq_mul]
  push_cast
  ring
theorem firstSideWeightedCircle_apply
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    WeightedCircle.circleHomeomorph
        (firstSideWeights r) (firstSideWeights_positive hr)
        (firstSideWeights_ne_nil hr)
        (Circle.exp (PolygonCell.sideAngle (0 : Fin (r + 1)) t)) =
      Circle.exp
        (2 * Real.pi / (4 * r) * (r * (t : ℝ))) := by
  let i :
      Fin (firstSideWeights r).length :=
    ⟨0, by simp only [firstSideWeights_length]; omega⟩
  have h :=
    WeightedCircle.circleHomeomorph_exp_index_add'
      (firstSideWeights r) (firstSideWeights_positive hr)
      (firstSideWeights_ne_nil hr) i t
  rw [show PolygonCell.sideAngle (0 : Fin (r + 1)) t =
      2 * Real.pi / (firstSideWeights r).length *
        ((i : ℝ) + (t : ℝ)) by
    unfold PolygonCell.sideAngle
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, i,
      firstSideWeights_length]
    ring]
  rw [h]
  congr 1
  simp only [firstSideWeights_sum, firstSideWeights_get_zero,
    i, List.take_zero, List.sum_nil, Nat.cast_zero,
    zero_add]
  push_cast
  ring
theorem finalSideBoundaryHomeomorph_apply
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    finalSideBoundaryHomeomorph l hl
        (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)) =
      circleBoundaryHomeomorph
        (Circle.exp
          (-(Real.pi / 4) + Real.pi / 2 * (t : ℝ))) := by
  change
    circleBoundaryHomeomorph
        (quarterRotation
          (WeightedCircle.circleHomeomorph
            (finalSideWeights l) (finalSideWeights_positive hl)
            (finalSideWeights_ne_nil hl)
            (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)))) =
      _
  rw [finalSideWeightedCircle_apply l hl t]
  apply congrArg circleBoundaryHomeomorph
  change
    Circle.exp (Real.pi / 4) *
        Circle.exp
          (2 * Real.pi / (4 * l) *
            (3 * l + l * (t : ℝ))) =
      Circle.exp
        (-(Real.pi / 4) + Real.pi / 2 * (t : ℝ))
  rw [← Circle.exp_add]
  apply Circle.exp_eq_exp.mpr
  refine ⟨1, ?_⟩
  have hlReal : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp [hlReal]
  ring
theorem firstSideBoundaryHomeomorph_apply
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    firstSideBoundaryHomeomorph r hr
        (Circle.exp (PolygonCell.sideAngle (0 : Fin (r + 1)) t)) =
      circleBoundaryHomeomorph
        (Circle.exp
          (Real.pi / 4 - Real.pi / 2 * (t : ℝ))) := by
  change
    circleBoundaryHomeomorph
        (quarterRotation
          ((Homeomorph.inv Circle)
            (WeightedCircle.circleHomeomorph
              (firstSideWeights r) (firstSideWeights_positive hr)
              (firstSideWeights_ne_nil hr)
              (Circle.exp
                (PolygonCell.sideAngle (0 : Fin (r + 1)) t))))) =
      _
  rw [firstSideWeightedCircle_apply r hr t]
  apply congrArg circleBoundaryHomeomorph
  change
    Circle.exp (Real.pi / 4) *
        (Circle.exp
          (2 * Real.pi / (4 * r) * (r * (t : ℝ))))⁻¹ =
      Circle.exp
        (Real.pi / 4 - Real.pi / 2 * (t : ℝ))
  rw [← Circle.exp_neg, ← Circle.exp_add]
  congr 1
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrReal]
  ring
theorem finalSide_eq_firstSide_symm
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) (t : unitInterval) :
    finalSideBoundaryHomeomorph l hl
        (Circle.exp (PolygonCell.sideAngle (Fin.last l) t)) =
      firstSideBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1))
            (unitInterval.symm t))) := by
  rw [finalSideBoundaryHomeomorph_apply,
    firstSideBoundaryHomeomorph_apply]
  apply congrArg circleBoundaryHomeomorph
  apply Circle.exp_eq_exp.mpr
  refine ⟨0, ?_⟩
  simp only [unitInterval.coe_symm_eq, Int.cast_zero, zero_mul, add_zero]
  ring
theorem finalSideBoundaryHomeomorph_re
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp (PolygonCell.sideAngle (Fin.last l) t))).1.re = 1 := by
  rw [finalSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  apply radialToBoundary_re_eq_one_of_angle
  constructor <;> nlinarith [t.property.1, t.property.2, Real.pi_pos]
theorem firstSideBoundaryHomeomorph_re
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    (firstSideBoundaryHomeomorph r hr
      (Circle.exp
        (PolygonCell.sideAngle (0 : Fin (r + 1)) t))).1.re = 1 := by
  rw [firstSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  apply radialToBoundary_re_eq_one_of_angle
  constructor <;> nlinarith [t.property.1, t.property.2, Real.pi_pos]
noncomputable def finalSideCellHomeomorph (l : ℕ) (hl : 0 < l) :
    PolygonCell (l + 1) ≃ₜ square :=
  cellSquareHomeomorph (finalSideBoundaryHomeomorph l hl)
noncomputable def firstSideCellHomeomorph (r : ℕ) (hr : 0 < r) :
    PolygonCell (r + 1) ≃ₜ square :=
  cellSquareHomeomorph (firstSideBoundaryHomeomorph r hr)
@[simp]
theorem finalSideCellHomeomorph_side
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    finalSideCellHomeomorph l hl
        (PolygonCell.side (Fin.last l) t) =
      boundaryInclusion
        (finalSideBoundaryHomeomorph l hl
          (Circle.exp (PolygonCell.sideAngle (Fin.last l) t))) := by
  exact cellSquareHomeomorph_ofCircle
    (finalSideBoundaryHomeomorph l hl)
    (Circle.exp (PolygonCell.sideAngle (Fin.last l) t))
@[simp]
theorem firstSideCellHomeomorph_side
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    firstSideCellHomeomorph r hr
        (PolygonCell.side (0 : Fin (r + 1)) t) =
      boundaryInclusion
        (firstSideBoundaryHomeomorph r hr
          (Circle.exp
            (PolygonCell.sideAngle (0 : Fin (r + 1)) t))) := by
  exact cellSquareHomeomorph_ofCircle
    (firstSideBoundaryHomeomorph r hr)
    (Circle.exp (PolygonCell.sideAngle (0 : Fin (r + 1)) t))
theorem finalSideCell_eq_firstSideCell_symm
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) (t : unitInterval) :
    (finalSideCellHomeomorph l hl
        (PolygonCell.side (Fin.last l) t)).1 =
      (firstSideCellHomeomorph r hr
        (PolygonCell.side (0 : Fin (r + 1))
          (unitInterval.symm t))).1 := by
  rw [finalSideCellHomeomorph_side, firstSideCellHomeomorph_side]
  exact congrArg (fun z : boundary ↦ z.1)
    (finalSide_eq_firstSide_symm l r hl hr t)
theorem finalSideCellHomeomorph_side_re
    (l : ℕ) (hl : 0 < l) (t : unitInterval) :
    (finalSideCellHomeomorph l hl
      (PolygonCell.side (Fin.last l) t)).1.re = 1 := by
  rw [finalSideCellHomeomorph_side]
  exact finalSideBoundaryHomeomorph_re l hl t
theorem firstSideCellHomeomorph_side_re
    (r : ℕ) (hr : 0 < r) (t : unitInterval) :
    (firstSideCellHomeomorph r hr
      (PolygonCell.side (0 : Fin (r + 1)) t)).1.re = 1 := by
  rw [firstSideCellHomeomorph_side]
  exact firstSideBoundaryHomeomorph_re r hr t
@[simp]
theorem finalSideBoundaryHomeomorph_zero_im
    (l : ℕ) (hl : 0 < l) :
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp
        (PolygonCell.sideAngle (Fin.last l) 0))).1.im = -1 := by
  rw [finalSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  change
    (radialToBoundary
      (Circle.exp (-(Real.pi / 4) + Real.pi / 2 * (0 : ℝ)))
      _).im = -1
  unfold radialToBoundary
  rw [Complex.div_ofReal_im]
  simp only [mul_zero, add_zero, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg, Real.sin_pi_div_four, maxAbs]
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Real.cos_pi_div_four]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hhalf : 0 < Real.sqrt 2 / 2 := div_pos hsqrt (by norm_num)
  rw [abs_of_pos hhalf, abs_neg, abs_of_pos hhalf, max_self]
  field_simp [hsqrt.ne']
@[simp]
theorem finalSideBoundaryHomeomorph_one_im
    (l : ℕ) (hl : 0 < l) :
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp
        (PolygonCell.sideAngle (Fin.last l) 1))).1.im = 1 := by
  rw [finalSideBoundaryHomeomorph_apply]
  rw [circleBoundaryHomeomorph_val]
  change
    (radialToBoundary
      (Circle.exp (-(Real.pi / 4) + Real.pi / 2 * (1 : ℝ)))
      _).im = 1
  unfold radialToBoundary
  rw [Complex.div_ofReal_im]
  simp only [mul_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hangle :
      -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
  rw [hangle, Real.sin_pi_div_four]
  simp only [maxAbs, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hhalf : 0 < Real.sqrt 2 / 2 := div_pos hsqrt (by norm_num)
  rw [abs_of_pos hhalf, max_self]
  field_simp [hsqrt.ne']
theorem exists_finalSideCellHomeomorph_side_of_re_eq_one
    (l : ℕ) (hl : 0 < l) (z : square) (hz : z.1.re = 1) :
    ∃ t : unitInterval,
      finalSideCellHomeomorph l hl
        (PolygonCell.side (Fin.last l) t) = z := by
  have hzIm : z.1.im ∈ Set.Icc (-1 : ℝ) 1 := by
    have him := abs_im_le_maxAbs z.1 |>.trans z.2
    rw [abs_le] at him
    exact him
  let seamIm : unitInterval → ℝ := fun t ↦
    (finalSideCellHomeomorph l hl
      (PolygonCell.side (Fin.last l) t)).1.im
  have hcontinuous : Continuous seamIm := by
    dsimp [seamIm]
    fun_prop
  have hzero : seamIm 0 = -1 := by
    dsimp [seamIm]
    rw [finalSideCellHomeomorph_side]
    exact finalSideBoundaryHomeomorph_zero_im l hl
  have hone : seamIm 1 = 1 := by
    dsimp [seamIm]
    rw [finalSideCellHomeomorph_side]
    exact finalSideBoundaryHomeomorph_one_im l hl
  have hrange : z.1.im ∈ Set.range seamIm := by
    apply (intermediate_value_univ (0 : unitInterval) 1 hcontinuous)
    simpa only [hzero, hone] using hzIm
  rcases hrange with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext
  apply Complex.ext
  · exact (finalSideCellHomeomorph_side_re l hl t).trans hz.symm
  · exact ht
theorem exists_firstSideCellHomeomorph_side_of_re_eq_one
    (r : ℕ) (hr : 0 < r) (z : square) (hz : z.1.re = 1) :
    ∃ t : unitInterval,
      firstSideCellHomeomorph r hr
        (PolygonCell.side (0 : Fin (r + 1)) t) = z := by
  obtain ⟨t, ht⟩ :=
    exists_finalSideCellHomeomorph_side_of_re_eq_one r hr z hz
  refine ⟨unitInterval.symm t, ?_⟩
  apply Subtype.ext
  exact (finalSideCell_eq_firstSideCell_symm r r hr hr t).symm.trans
    (congrArg Subtype.val ht)
noncomputable def leftPlacement : C(square, square) where
  toFun z :=
    ⟨Complex.mk ((z.1.re - 1) / 2) z.1.im, by
      change max |(z.1.re - 1) / 2| |z.1.im| ≤ 1
      have hre := abs_re_le_maxAbs z.1 |>.trans z.2
      have him := abs_im_le_maxAbs z.1 |>.trans z.2
      rw [abs_le] at hre him
      apply max_le
      · rw [abs_le]
        constructor <;> linarith [hre.1, hre.2]
      · exact (abs_le.mpr him)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : square ↦
      Complex.mk ((z.1.re - 1) / 2) z.1.im)
    have hre : Continuous (fun z : square ↦ (z.1.re - 1) / 2) := by
      fun_prop
    have him : Continuous (fun z : square ↦ z.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    convert
      (Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp him).mul
          (continuous_const : Continuous (fun _ : square ↦ Complex.I))) using 1
    funext z
    apply Complex.ext <;> simp
noncomputable def rightPlacement : C(square, square) where
  toFun z :=
    ⟨Complex.mk ((1 - z.1.re) / 2) z.1.im, by
      change max |(1 - z.1.re) / 2| |z.1.im| ≤ 1
      have hre := abs_re_le_maxAbs z.1 |>.trans z.2
      have him := abs_im_le_maxAbs z.1 |>.trans z.2
      rw [abs_le] at hre him
      apply max_le
      · rw [abs_le]
        constructor <;> linarith [hre.1, hre.2]
      · exact (abs_le.mpr him)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun z : square ↦
      Complex.mk ((1 - z.1.re) / 2) z.1.im)
    have hre : Continuous (fun z : square ↦ (1 - z.1.re) / 2) := by
      fun_prop
    have him : Continuous (fun z : square ↦ z.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    convert
      (Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp him).mul
          (continuous_const : Continuous (fun _ : square ↦ Complex.I))) using 1
    funext z
    apply Complex.ext <;> simp
@[simp]
theorem leftPlacement_re (z : square) :
    (leftPlacement z).1.re = (z.1.re - 1) / 2 :=
  rfl
@[simp]
theorem leftPlacement_im (z : square) :
    (leftPlacement z).1.im = z.1.im :=
  rfl
@[simp]
theorem rightPlacement_re (z : square) :
    (rightPlacement z).1.re = (1 - z.1.re) / 2 :=
  rfl
@[simp]
theorem rightPlacement_im (z : square) :
    (rightPlacement z).1.im = z.1.im :=
  rfl
theorem leftPlacement_injective : Function.Injective leftPlacement := by
  intro z w h
  apply Subtype.ext
  apply Complex.ext
  · have hre := congrArg (fun q : square ↦ q.1.re) h
    simp only [leftPlacement_re] at hre
    linarith
  · simpa only [leftPlacement_im] using
      congrArg (fun q : square ↦ q.1.im) h
theorem rightPlacement_injective : Function.Injective rightPlacement := by
  intro z w h
  apply Subtype.ext
  apply Complex.ext
  · have hre := congrArg (fun q : square ↦ q.1.re) h
    simp only [rightPlacement_re] at hre
    linarith
  · simpa only [rightPlacement_im] using
      congrArg (fun q : square ↦ q.1.im) h
theorem leftPlacement_re_nonpos (z : square) :
    (leftPlacement z).1.re ≤ 0 := by
  have hre := abs_re_le_maxAbs z.1 |>.trans z.2
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_trans (le_abs_self _) hre)) (by norm_num)
theorem rightPlacement_re_nonneg (z : square) :
    0 ≤ (rightPlacement z).1.re := by
  have hre := abs_re_le_maxAbs z.1 |>.trans z.2
  exact div_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) hre))
    (by norm_num)
theorem leftPlacement_eq_rightPlacement_of_re_eq_one
    (z w : square) (hreZ : z.1.re = 1) (hreW : w.1.re = 1)
    (him : z.1.im = w.1.im) :
    leftPlacement z = rightPlacement w := by
  apply Subtype.ext
  apply Complex.ext <;> simp [hreZ, hreW, him]
theorem exists_leftPlacement_of_re_nonpos
    (z : square) (hz : z.1.re ≤ 0) :
    ∃ w : square, leftPlacement w = z := by
  let w : ℂ := Complex.mk (2 * z.1.re + 1) z.1.im
  have hw : w ∈ square := by
    change max |2 * z.1.re + 1| |z.1.im| ≤ 1
    have hre := abs_re_le_maxAbs z.1 |>.trans z.2
    have him := abs_im_le_maxAbs z.1 |>.trans z.2
    rw [abs_le] at hre him
    apply max_le
    · rw [abs_le]
      constructor <;> linarith [hre.1, hz]
    · exact abs_le.mpr him
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply Complex.ext <;> simp [w]
theorem exists_rightPlacement_of_re_nonneg
    (z : square) (hz : 0 ≤ z.1.re) :
    ∃ w : square, rightPlacement w = z := by
  let w : ℂ := Complex.mk (1 - 2 * z.1.re) z.1.im
  have hw : w ∈ square := by
    change max |1 - 2 * z.1.re| |z.1.im| ≤ 1
    have hre := abs_re_le_maxAbs z.1 |>.trans z.2
    have him := abs_im_le_maxAbs z.1 |>.trans z.2
    rw [abs_le] at hre him
    apply max_le
    · rw [abs_le]
      constructor <;> linarith [hre.2, hz]
    · exact abs_le.mpr him
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply Complex.ext <;> simp [w]
theorem leftPlacement_or_rightPlacement (z : square) :
    (∃ w : square, leftPlacement w = z) ∨
      (∃ w : square, rightPlacement w = z) := by
  rcases le_total z.1.re 0 with h | h
  · exact Or.inl (exists_leftPlacement_of_re_nonpos z h)
  · exact Or.inr (exists_rightPlacement_of_re_nonneg z h)
abbrev SquarePair :=
  Sum square square
inductive SeamGenerator : SquarePair → SquarePair → Prop
  | glue (z w : square) (hz : z.1.re = 1) (hw : w.1.re = 1)
      (him : z.1.im = w.1.im) :
      SeamGenerator (.inl z) (.inr w)
abbrev seamSetoid : Setoid SquarePair :=
  Relation.EqvGen.setoid SeamGenerator
abbrev SquareGluing :=
  Quotient seamSetoid
noncomputable def squarePairMerge : SquarePair → square :=
  Sum.elim leftPlacement rightPlacement
theorem continuous_squarePairMerge :
    Continuous squarePairMerge :=
  leftPlacement.continuous.sumElim rightPlacement.continuous
theorem squarePairMerge_eq_of_seamGenerator
    {x y : SquarePair} (hxy : SeamGenerator x y) :
    squarePairMerge x = squarePairMerge y := by
  cases hxy with
  | glue z w hz hw him =>
      exact leftPlacement_eq_rightPlacement_of_re_eq_one z w hz hw him
theorem squarePairMerge_respects
    {x y : SquarePair} (hxy : Relation.EqvGen SeamGenerator x y) :
    squarePairMerge x = squarePairMerge y := by
  induction hxy with
  | rel _ _ h => exact squarePairMerge_eq_of_seamGenerator h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem square_re_le_one (z : square) :
    z.1.re ≤ 1 :=
  (le_abs_self z.1.re).trans (abs_re_le_maxAbs z.1 |>.trans z.2)
theorem squarePairMerge_eqvGen_inl_inr
    (z w : square)
    (hzw : squarePairMerge (.inl z) = squarePairMerge (.inr w)) :
    Relation.EqvGen SeamGenerator (.inl z) (.inr w) := by
  have hre := congrArg (fun q : square ↦ q.1.re) hzw
  have hz : z.1.re = 1 := by
    simp only [squarePairMerge, Sum.elim_inl, Sum.elim_inr,
      leftPlacement_re, rightPlacement_re] at hre
    linarith [square_re_le_one z, square_re_le_one w]
  have hw : w.1.re = 1 := by
    simp only [squarePairMerge, Sum.elim_inl, Sum.elim_inr,
      leftPlacement_re, rightPlacement_re] at hre
    linarith [square_re_le_one z, square_re_le_one w]
  have him : z.1.im = w.1.im := by
    simpa only [squarePairMerge, Sum.elim_inl, Sum.elim_inr,
      leftPlacement_im, rightPlacement_im] using
        congrArg (fun q : square ↦ q.1.im) hzw
  exact Relation.EqvGen.rel _ _
    (SeamGenerator.glue z w hz hw him)
theorem squarePairMerge_eqvGen_of_eq
    {x y : SquarePair} (hxy : squarePairMerge x = squarePairMerge y) :
    Relation.EqvGen SeamGenerator x y := by
  cases x with
  | inl z =>
      cases y with
      | inl w =>
          have hzw : z = w := leftPlacement_injective hxy
          subst w
          exact Relation.EqvGen.refl _
      | inr w =>
          exact squarePairMerge_eqvGen_inl_inr z w hxy
  | inr z =>
      cases y with
      | inl w =>
          exact Relation.EqvGen.symm _ _
            (squarePairMerge_eqvGen_inl_inr w z hxy.symm)
      | inr w =>
          have hzw : z = w := rightPlacement_injective hxy
          subst w
          exact Relation.EqvGen.refl _
noncomputable def squareGluingMap : C(SquareGluing, square) where
  toFun :=
    Quotient.lift squarePairMerge fun _ _ hxy ↦ squarePairMerge_respects hxy
  continuous_toFun :=
    continuous_squarePairMerge.quotient_lift fun _ _ hxy ↦
      squarePairMerge_respects hxy
@[simp]
theorem squareGluingMap_mk (x : SquarePair) :
    squareGluingMap (@Quotient.mk'' SquarePair seamSetoid x) =
      squarePairMerge x :=
  rfl
theorem squareGluingMap_injective :
    Function.Injective squareGluingMap := by
  intro q r hqr
  induction q using Quotient.inductionOn' with
  | _ x =>
      induction r using Quotient.inductionOn' with
      | _ y =>
          apply Quotient.sound
          apply squarePairMerge_eqvGen_of_eq
          simpa only [squareGluingMap_mk] using hqr
theorem squareGluingMap_surjective :
    Function.Surjective squareGluingMap := by
  intro z
  rcases leftPlacement_or_rightPlacement z with ⟨w, hw⟩ | ⟨w, hw⟩
  · refine ⟨@Quotient.mk'' SquarePair seamSetoid (.inl w), ?_⟩
    change leftPlacement w = z
    exact hw
  · refine ⟨@Quotient.mk'' SquarePair seamSetoid (.inr w), ?_⟩
    change rightPlacement w = z
    exact hw
theorem isCompact_square : IsCompact square :=
  isCompact_iff_isClosed_bounded.mpr ⟨isClosed_square, isBounded_square⟩
noncomputable def squareGluingHomeomorph : SquareGluing ≃ₜ square := by
  letI : CompactSpace square :=
    isCompact_iff_compactSpace.mp isCompact_square
  let e : SquareGluing ≃ square :=
    Equiv.ofBijective squareGluingMap
      ⟨squareGluingMap_injective, squareGluingMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := e) squareGluingMap.continuous
@[simp]
theorem squareGluingHomeomorph_apply (q : SquareGluing) :
    squareGluingHomeomorph q = squareGluingMap q :=
  rfl
abbrev ChildPair (l r : ℕ) :=
  Sum (PolygonCell (l + 1)) (PolygonCell (r + 1))
inductive ChildSeamGenerator (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ChildPair l r → ChildPair l r → Prop
  | glue (z : PolygonCell (l + 1)) (w : PolygonCell (r + 1))
      (hz : (finalSideCellHomeomorph l hl z).1.re = 1)
      (hw : (firstSideCellHomeomorph r hr w).1.re = 1)
      (him :
        (finalSideCellHomeomorph l hl z).1.im =
          (firstSideCellHomeomorph r hr w).1.im) :
      ChildSeamGenerator l r hl hr (.inl z) (.inr w)
abbrev childSeamSetoid (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    Setoid (ChildPair l r) :=
  Relation.EqvGen.setoid (ChildSeamGenerator l r hl hr)
abbrev ChildGluing (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :=
  Quotient (childSeamSetoid l r hl hr)
noncomputable def childPairSquarePairHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ChildPair l r ≃ₜ SquarePair :=
  Homeomorph.sumCongr
    (finalSideCellHomeomorph l hl)
    (firstSideCellHomeomorph r hr)
@[simp]
theorem childPairSquarePairHomeomorph_inl
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (l + 1)) :
    childPairSquarePairHomeomorph l r hl hr (.inl z) =
      .inl (finalSideCellHomeomorph l hl z) :=
  rfl
@[simp]
theorem childPairSquarePairHomeomorph_inr
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (r + 1)) :
    childPairSquarePairHomeomorph l r hl hr (.inr z) =
      .inr (firstSideCellHomeomorph r hr z) :=
  rfl
theorem childSeamGenerator_map
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy : ChildSeamGenerator l r hl hr x y) :
    SeamGenerator
      (childPairSquarePairHomeomorph l r hl hr x)
      (childPairSquarePairHomeomorph l r hl hr y) := by
  cases hxy with
  | glue z w hz hw him =>
      exact SeamGenerator.glue
        (finalSideCellHomeomorph l hl z)
        (firstSideCellHomeomorph r hr w) hz hw him
theorem childSeamGenerator_comap
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy :
      SeamGenerator
        (childPairSquarePairHomeomorph l r hl hr x)
        (childPairSquarePairHomeomorph l r hl hr y)) :
    ChildSeamGenerator l r hl hr x y := by
  cases x <;> cases y
  all_goals
    cases hxy
  case inl.inr.glue z w hz hw him =>
    exact ChildSeamGenerator.glue z w hz hw him
theorem childSeam_eqvGen_iff
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : ChildPair l r) :
    Relation.EqvGen (ChildSeamGenerator l r hl hr) x y ↔
      Relation.EqvGen SeamGenerator
        (childPairSquarePairHomeomorph l r hl hr x)
        (childPairSquarePairHomeomorph l r hl hr y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact Relation.EqvGen.rel _ _
          (childSeamGenerator_map l r hl hr h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hxy
    let e := childPairSquarePairHomeomorph l r hl hr
    have hcomap :
        ∀ {u v : SquarePair}, Relation.EqvGen SeamGenerator u v →
          Relation.EqvGen (ChildSeamGenerator l r hl hr)
            (e.symm u) (e.symm v) := by
      intro u v huv
      induction huv with
      | rel _ _ h =>
          apply Relation.EqvGen.rel _ _
          apply childSeamGenerator_comap l r hl hr
          simpa only [e, Homeomorph.apply_symm_apply] using h
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ =>
          exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    simpa only [e, Homeomorph.symm_apply_apply] using hcomap hxy
noncomputable def childGluingHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ChildGluing l r hl hr ≃ₜ square :=
  (Homeomorph.Quotient.congr
      (childPairSquarePairHomeomorph l r hl hr)
      (childSeam_eqvGen_iff l r hl hr)).trans
    squareGluingHomeomorph
theorem PolygonCell.side_injective_of_two_le
    {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Function.Injective (PolygonCell.side i) := by
  intro s t hst
  have hexp :
      Circle.exp (PolygonCell.sideAngle i s) =
        Circle.exp (PolygonCell.sideAngle i t) := by
    apply Circle.ext
    exact congrArg PolygonCell.val hst
  let a : ℝ := 2 * Real.pi * i.val / n
  let b : ℝ := 2 * Real.pi * (i.val + 1) / n
  have hnpos : 0 < (n : ℝ) := by positivity
  have hab : b - a < 2 * Real.pi := by
    have hnTwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnOne : (1 : ℝ) < n := lt_of_lt_of_le (by norm_num) hnTwo
    have hcalc : b - a = (2 * Real.pi) / n := by
      dsimp [a, b]
      field_simp
      ring
    rw [hcalc, div_lt_iff₀ hnpos]
    nlinarith [Real.pi_pos]
  have hsMem : PolygonCell.sideAngle i s ∈ Set.Icc a b := by
    dsimp [PolygonCell.sideAngle, a, b]
    constructor
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [s.property.1, Real.pi_pos]
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [s.property.2, Real.pi_pos]
  have htMem : PolygonCell.sideAngle i t ∈ Set.Icc a b := by
    dsimp [PolygonCell.sideAngle, a, b]
    constructor
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [t.property.1, Real.pi_pos]
    · apply div_le_div_of_nonneg_right _ hnpos.le
      nlinarith [t.property.2, Real.pi_pos]
  have hangle :=
    Circle.exp_injOn_Icc hab hsMem htMem hexp
  apply Subtype.ext
  dsimp [PolygonCell.sideAngle] at hangle
  have hfactor : 2 * Real.pi / n ≠ 0 := by positivity
  have hargs :
      (i.val : ℝ) + (s : ℝ) =
        (i.val : ℝ) + (t : ℝ) := by
    apply mul_left_cancel₀ hfactor
    calc
      (2 * Real.pi / n) * ((i.val : ℝ) + (s : ℝ)) =
          2 * Real.pi * ((i.val : ℝ) + (s : ℝ)) / n := by ring
      _ = 2 * Real.pi * ((i.val : ℝ) + (t : ℝ)) / n := hangle
      _ = (2 * Real.pi / n) * ((i.val : ℝ) + (t : ℝ)) := by ring
  exact add_left_cancel hargs
inductive ParamChildSeamGenerator (l r : ℕ) :
    ChildPair l r → ChildPair l r → Prop
  | glue (t : unitInterval) :
      ParamChildSeamGenerator l r
        (.inl (PolygonCell.side (Fin.last l) t))
        (.inr
          (PolygonCell.side (0 : Fin (r + 1))
            (unitInterval.symm t)))
theorem paramChildSeamGenerator_to_childSeam
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy : ParamChildSeamGenerator l r x y) :
    ChildSeamGenerator l r hl hr x y := by
  cases hxy with
  | glue t =>
      refine ChildSeamGenerator.glue _ _
        (finalSideCellHomeomorph_side_re l hl t)
        (firstSideCellHomeomorph_side_re r hr (unitInterval.symm t)) ?_
      exact congrArg Complex.im
        (finalSideCell_eq_firstSideCell_symm l r hl hr t)
theorem childSeamGenerator_to_paramEqvGen
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    {x y : ChildPair l r}
    (hxy : ChildSeamGenerator l r hl hr x y) :
    Relation.EqvGen (ParamChildSeamGenerator l r) x y := by
  cases hxy with
  | glue z w hz hw him =>
      obtain ⟨t, ht⟩ :=
        exists_finalSideCellHomeomorph_side_of_re_eq_one l hl
          (finalSideCellHomeomorph l hl z) hz
      obtain ⟨u, hu⟩ :=
        exists_firstSideCellHomeomorph_side_of_re_eq_one r hr
          (firstSideCellHomeomorph r hr w) hw
      have hzSide : z = PolygonCell.side (Fin.last l) t := by
        apply (finalSideCellHomeomorph l hl).injective
        exact ht.symm
      have hwSide :
          w = PolygonCell.side (0 : Fin (r + 1)) u := by
        apply (firstSideCellHomeomorph r hr).injective
        exact hu.symm
      have hSquare :
          finalSideCellHomeomorph l hl z =
            firstSideCellHomeomorph r hr w := by
        apply Subtype.ext
        apply Complex.ext
        · exact hz.trans hw.symm
        · exact him
      have hside :
          PolygonCell.side (0 : Fin (r + 1)) u =
            PolygonCell.side (0 : Fin (r + 1))
              (unitInterval.symm t) := by
        apply (firstSideCellHomeomorph r hr).injective
        calc
          firstSideCellHomeomorph r hr
              (PolygonCell.side (0 : Fin (r + 1)) u) =
              firstSideCellHomeomorph r hr w := congrArg _ hwSide.symm
          _ = finalSideCellHomeomorph l hl z := hSquare.symm
          _ = finalSideCellHomeomorph l hl
              (PolygonCell.side (Fin.last l) t) := congrArg _ hzSide
          _ = firstSideCellHomeomorph r hr
              (PolygonCell.side (0 : Fin (r + 1))
                (unitInterval.symm t)) := by
                apply Subtype.ext
                exact finalSideCell_eq_firstSideCell_symm l r hl hr t
      have hut : u = unitInterval.symm t :=
        PolygonCell.side_injective_of_two_le
          (n := r + 1) (by omega) (0 : Fin (r + 1)) hside
      subst u
      rw [hzSide, hwSide]
      exact Relation.EqvGen.rel _ _
        (ParamChildSeamGenerator.glue t)
theorem paramChildSeam_eqvGen_iff
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : ChildPair l r) :
    Relation.EqvGen (ParamChildSeamGenerator l r) x y ↔
      Relation.EqvGen (ChildSeamGenerator l r hl hr) x y := by
  constructor
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact Relation.EqvGen.rel _ _
          (paramChildSeamGenerator_to_childSeam l r hl hr h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hxy
    induction hxy with
    | rel _ _ h =>
        exact childSeamGenerator_to_paramEqvGen l r hl hr h
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
abbrev paramChildSeamSetoid (l r : ℕ) :
    Setoid (ChildPair l r) :=
  Relation.EqvGen.setoid (ParamChildSeamGenerator l r)
abbrev ParamChildGluing (l r : ℕ) :=
  Quotient (paramChildSeamSetoid l r)
noncomputable def paramChildGluingHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    ParamChildGluing l r ≃ₜ square :=
  (Homeomorph.Quotient.congrRight
      (paramChildSeam_eqvGen_iff l r hl hr)).trans
    (childGluingHomeomorph l r hl hr)
noncomputable def finalOldArcLocal
    (l : ℕ) (hl : 0 < l) : C(Set.Icc (0 : ℝ) l, square) where
  toFun s :=
    finalSideCellHomeomorph l hl
      (PolygonCell.ofCircle (l + 1)
        (Circle.exp (2 * Real.pi * s.1 / (l + 1))))
  continuous_toFun := by
    apply (finalSideCellHomeomorph l hl).continuous.comp
    apply (PolygonCell.ofCircle (l + 1)).continuous.comp
    apply Circle.exp.continuous.comp
    fun_prop
noncomputable def firstOldArcLocal
    (r : ℕ) (hr : 0 < r) : C(Set.Icc (0 : ℝ) r, square) where
  toFun s :=
    firstSideCellHomeomorph r hr
      (PolygonCell.ofCircle (r + 1)
        (Circle.exp
          (2 * Real.pi * (1 + s.1) / (r + 1))))
  continuous_toFun := by
    apply (firstSideCellHomeomorph r hr).continuous.comp
    apply (PolygonCell.ofCircle (r + 1)).continuous.comp
    apply Circle.exp.continuous.comp
    fun_prop
@[simp]
theorem finalOldArcLocal_apply
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    finalOldArcLocal l hl s =
      finalSideCellHomeomorph l hl
        (PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * s.1 / (l + 1)))) :=
  rfl
@[simp]
theorem firstOldArcLocal_apply
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    firstOldArcLocal r hr s =
      firstSideCellHomeomorph r hr
        (PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1)))) :=
  rfl
theorem finalOldArcLocal_re_eq_one_iff_endpoint
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArcLocal l hl s).1.re = 1 ↔
      s.1 = 0 ∨ s.1 = l := by
  constructor
  · intro hre
    obtain ⟨t, ht⟩ :=
      exists_finalSideCellHomeomorph_side_of_re_eq_one l hl
        (finalOldArcLocal l hl s) hre
    have hcell :
        PolygonCell.ofCircle (l + 1)
            (Circle.exp (2 * Real.pi * s.1 / (l + 1))) =
          PolygonCell.side (Fin.last l) t := by
      apply (finalSideCellHomeomorph l hl).injective
      exact ht.symm
    have hexp :
        Circle.exp (2 * Real.pi * s.1 / (l + 1)) =
          Circle.exp
            (2 * Real.pi * ((l : ℝ) + (t : ℝ)) / (l + 1)) := by
      apply Circle.ext
      simpa [PolygonCell.ofCircle, PolygonCell.side,
        PolygonCell.sideAngle] using congrArg PolygonCell.val hcell
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    have hnpos : 0 < (l + 1 : ℝ) := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have heq :
        s.1 = (l : ℝ) + (t : ℝ) + (k : ℝ) * (l + 1) := by
      field_simp [hnpos.ne'] at hk
      nlinarith [Real.pi_pos]
    have hkUpper : (k : ℝ) ≤ 0 := by
      nlinarith [s.2.2, t.property.1, hnpos]
    have hkLower : (-1 : ℝ) ≤ k := by
      nlinarith [s.2.1, t.property.2, hnpos]
    have hkUpperInt : k ≤ 0 := by exact_mod_cast hkUpper
    have hkLowerInt : (-1 : ℤ) ≤ k := by exact_mod_cast hkLower
    have hkCases : k = -1 ∨ k = 0 := by omega
    rcases hkCases with rfl | rfl
    · left
      norm_num at heq
      nlinarith [s.2.1, t.property.2]
    · right
      norm_num at heq
      exact_mod_cast (by nlinarith [s.2.2, t.property.1] :
        s.1 = (l : ℝ))
  · intro hs
    rcases hs with hs | hs
    · have hs0 : s = ⟨0, by constructor <;> positivity⟩ :=
        Subtype.ext hs
      subst s
      rw [finalOldArcLocal_apply]
      norm_num
      change
        (finalSideCellHomeomorph l hl
          (PolygonCell.ofCircle (l + 1) 1)).1.re = 1
      have hcell :
          PolygonCell.ofCircle (l + 1) 1 =
            PolygonCell.side (Fin.last l) 1 := by
        change
          PolygonCell.ofCircle (l + 1) 1 =
            PolygonCell.ofCircle (l + 1)
              (Circle.exp (PolygonCell.sideAngle (Fin.last l) 1))
        apply congrArg (PolygonCell.ofCircle (l + 1))
        rw [← Circle.exp_zero]
        apply Circle.exp_eq_exp.mpr
        refine ⟨-1, ?_⟩
        simp [PolygonCell.sideAngle]
        field_simp [hl.ne']
        ring
      rw [hcell]
      exact finalSideCellHomeomorph_side_re l hl 1
    · have hsl : s = ⟨l, by simp⟩ := Subtype.ext hs
      subst s
      rw [finalOldArcLocal_apply]
      change
        (finalSideCellHomeomorph l hl
          (PolygonCell.ofCircle (l + 1)
            (Circle.exp (2 * Real.pi * l / (l + 1))))).1.re = 1
      have hcell :
          PolygonCell.ofCircle (l + 1)
              (Circle.exp (2 * Real.pi * l / (l + 1))) =
            PolygonCell.side (Fin.last l) 0 := by
        change
          PolygonCell.ofCircle (l + 1)
              (Circle.exp (2 * Real.pi * l / (l + 1))) =
            PolygonCell.ofCircle (l + 1)
              (Circle.exp
                (PolygonCell.sideAngle (Fin.last l) 0))
        apply congrArg (PolygonCell.ofCircle (l + 1))
        apply congrArg Circle.exp
        unfold PolygonCell.sideAngle
        simp only [Fin.val_last]
        push_cast
        ring
      rw [hcell]
      exact finalSideCellHomeomorph_side_re l hl 0
theorem finalOldArcLocal_zero_im
    (l : ℕ) (hl : 0 < l) :
    (finalOldArcLocal l hl ⟨0, by constructor <;> positivity⟩).1.im = 1 := by
  rw [finalOldArcLocal_apply]
  norm_num
  have hcell :
      PolygonCell.ofCircle (l + 1) 1 =
        PolygonCell.side (Fin.last l) 1 := by
    change
      PolygonCell.ofCircle (l + 1) 1 =
        PolygonCell.ofCircle (l + 1)
          (Circle.exp (PolygonCell.sideAngle (Fin.last l) 1))
    apply congrArg (PolygonCell.ofCircle (l + 1))
    rw [← Circle.exp_zero]
    apply Circle.exp_eq_exp.mpr
    refine ⟨-1, ?_⟩
    simp [PolygonCell.sideAngle]
    field_simp [hl.ne']
    ring
  rw [hcell, finalSideCellHomeomorph_side]
  exact finalSideBoundaryHomeomorph_one_im l hl
theorem finalOldArcLocal_last_im
    (l : ℕ) (hl : 0 < l) :
    (finalOldArcLocal l hl ⟨l, by simp⟩).1.im = -1 := by
  rw [finalOldArcLocal_apply]
  change
    (finalSideCellHomeomorph l hl
      (PolygonCell.ofCircle (l + 1)
        (Circle.exp (2 * Real.pi * l / (l + 1))))).1.im = -1
  have hcell :
      PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * l / (l + 1))) =
        PolygonCell.side (Fin.last l) 0 := by
    change
      PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * l / (l + 1))) =
        PolygonCell.ofCircle (l + 1)
          (Circle.exp
            (PolygonCell.sideAngle (Fin.last l) 0))
    apply congrArg (PolygonCell.ofCircle (l + 1))
    apply congrArg Circle.exp
    unfold PolygonCell.sideAngle
    simp only [Fin.val_last]
    push_cast
    ring
  rw [hcell, finalSideCellHomeomorph_side]
  exact finalSideBoundaryHomeomorph_zero_im l hl
theorem finalOldArcLocal_abs_im_eq_one_of_re_eq_one
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l)
    (hs : (finalOldArcLocal l hl s).1.re = 1) :
    |(finalOldArcLocal l hl s).1.im| = 1 := by
  rcases (finalOldArcLocal_re_eq_one_iff_endpoint l hl s).mp hs with h | h
  · have hs0 : s = ⟨0, by constructor <;> positivity⟩ := Subtype.ext h
    subst s
    rw [finalOldArcLocal_zero_im]
    norm_num
  · have hsl : s = ⟨l, by simp⟩ := Subtype.ext h
    subst s
    rw [finalOldArcLocal_last_im]
    norm_num
theorem firstOldArcLocal_re_eq_one_iff_endpoint
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArcLocal r hr s).1.re = 1 ↔
      s.1 = 0 ∨ s.1 = r := by
  constructor
  · intro hre
    obtain ⟨t, ht⟩ :=
      exists_firstSideCellHomeomorph_side_of_re_eq_one r hr
        (firstOldArcLocal r hr s) hre
    have hcell :
        PolygonCell.ofCircle (r + 1)
            (Circle.exp
              (2 * Real.pi * (1 + s.1) / (r + 1))) =
          PolygonCell.side (0 : Fin (r + 1)) t := by
      apply (firstSideCellHomeomorph r hr).injective
      exact ht.symm
    have hexp :
        Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1)) =
          Circle.exp (2 * Real.pi * (t : ℝ) / (r + 1)) := by
      apply Circle.ext
      simpa [PolygonCell.ofCircle, PolygonCell.side,
        PolygonCell.sideAngle] using congrArg PolygonCell.val hcell
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    have hnpos : 0 < (r + 1 : ℝ) := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have heq :
        1 + s.1 = (t : ℝ) + (k : ℝ) * (r + 1) := by
      field_simp [hnpos.ne'] at hk
      nlinarith [Real.pi_pos]
    have hkUpper : (k : ℝ) ≤ 1 := by
      nlinarith [s.2.2, t.property.1, hnpos]
    have hkLower : (0 : ℝ) ≤ k := by
      nlinarith [s.2.1, t.property.2, hnpos]
    have hkUpperInt : k ≤ 1 := by exact_mod_cast hkUpper
    have hkLowerInt : (0 : ℤ) ≤ k := by exact_mod_cast hkLower
    have hkCases : k = 0 ∨ k = 1 := by omega
    rcases hkCases with rfl | rfl
    · left
      norm_num at heq
      nlinarith [s.2.1, t.property.2]
    · right
      norm_num at heq
      exact_mod_cast (by nlinarith [s.2.2, t.property.1] :
        s.1 = (r : ℝ))
  · intro hs
    rcases hs with hs | hs
    · have hs0 : s = ⟨0, by constructor <;> positivity⟩ :=
        Subtype.ext hs
      subst s
      rw [firstOldArcLocal_apply]
      norm_num
      change
        (firstSideCellHomeomorph r hr
          (PolygonCell.ofCircle (r + 1)
            (Circle.exp (2 * Real.pi / (r + 1))))).1.re = 1
      have hcell :
          PolygonCell.ofCircle (r + 1)
              (Circle.exp (2 * Real.pi / (r + 1))) =
            PolygonCell.side (0 : Fin (r + 1)) 1 := by
        change
          PolygonCell.ofCircle (r + 1)
              (Circle.exp (2 * Real.pi / (r + 1))) =
            PolygonCell.ofCircle (r + 1)
              (Circle.exp
                (PolygonCell.sideAngle (0 : Fin (r + 1)) 1))
        apply congrArg (PolygonCell.ofCircle (r + 1))
        apply congrArg Circle.exp
        unfold PolygonCell.sideAngle
        norm_num
      rw [hcell]
      exact firstSideCellHomeomorph_side_re r hr 1
    · have hsr : s = ⟨r, by simp⟩ := Subtype.ext hs
      subst s
      rw [firstOldArcLocal_apply]
      change
        (firstSideCellHomeomorph r hr
          (PolygonCell.ofCircle (r + 1)
            (Circle.exp
              (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))))).1.re = 1
      have hcell :
          PolygonCell.ofCircle (r + 1)
              (Circle.exp
                (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))) =
            PolygonCell.side (0 : Fin (r + 1)) 0 := by
        apply PolygonCell.ext
        change
          (Circle.exp
              (2 * Real.pi * (1 + (r : ℝ)) / (r + 1)) : ℂ) =
            (Circle.exp (PolygonCell.sideAngle
              (0 : Fin (r + 1)) 0) : ℂ)
        apply congrArg (fun z : Circle ↦ (z : ℂ))
        apply Circle.exp_eq_exp.mpr
        refine ⟨1, ?_⟩
        simp [PolygonCell.sideAngle]
        field_simp [hr.ne']
        ring
      rw [hcell]
      exact firstSideCellHomeomorph_side_re r hr 0
theorem firstOldArcLocal_zero_im
    (r : ℕ) (hr : 0 < r) :
    (firstOldArcLocal r hr ⟨0, by constructor <;> positivity⟩).1.im = -1 := by
  rw [firstOldArcLocal_apply]
  norm_num
  have hcell :
      PolygonCell.ofCircle (r + 1)
          (Circle.exp (2 * Real.pi / (r + 1))) =
        PolygonCell.side (0 : Fin (r + 1)) 1 := by
    change
      PolygonCell.ofCircle (r + 1)
          (Circle.exp (2 * Real.pi / (r + 1))) =
        PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (PolygonCell.sideAngle (0 : Fin (r + 1)) 1))
    apply congrArg (PolygonCell.ofCircle (r + 1))
    apply congrArg Circle.exp
    unfold PolygonCell.sideAngle
    norm_num
  rw [hcell, firstSideCellHomeomorph_side]
  have h :=
    finalSide_eq_firstSide_symm r r hr hr (0 : unitInterval)
  have him := congrArg (fun z : boundary ↦ z.1.im) h
  calc
    (firstSideBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1)) 1))).1.im =
        (finalSideBoundaryHomeomorph r hr
          (Circle.exp
            (PolygonCell.sideAngle (Fin.last r) 0))).1.im := by
          simpa using him.symm
    _ = -1 := finalSideBoundaryHomeomorph_zero_im r hr
theorem firstOldArcLocal_last_im
    (r : ℕ) (hr : 0 < r) :
    (firstOldArcLocal r hr ⟨r, by simp⟩).1.im = 1 := by
  rw [firstOldArcLocal_apply]
  change
    (firstSideCellHomeomorph r hr
      (PolygonCell.ofCircle (r + 1)
        (Circle.exp
          (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))))).1.im = 1
  have hcell :
      PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + (r : ℝ)) / (r + 1))) =
        PolygonCell.side (0 : Fin (r + 1)) 0 := by
    apply PolygonCell.ext
    change
      (Circle.exp
          (2 * Real.pi * (1 + (r : ℝ)) / (r + 1)) : ℂ) =
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1)) 0) : ℂ)
    apply congrArg (fun z : Circle ↦ (z : ℂ))
    apply Circle.exp_eq_exp.mpr
    refine ⟨1, ?_⟩
    simp [PolygonCell.sideAngle]
    field_simp [hr.ne']
    ring
  rw [hcell, firstSideCellHomeomorph_side]
  have h :=
    finalSide_eq_firstSide_symm r r hr hr (1 : unitInterval)
  have him := congrArg (fun z : boundary ↦ z.1.im) h
  calc
    (firstSideBoundaryHomeomorph r hr
        (Circle.exp
          (PolygonCell.sideAngle (0 : Fin (r + 1)) 0))).1.im =
        (finalSideBoundaryHomeomorph r hr
          (Circle.exp
            (PolygonCell.sideAngle (Fin.last r) 1))).1.im := by
          simpa using him.symm
    _ = 1 := finalSideBoundaryHomeomorph_one_im r hr
theorem firstOldArcLocal_abs_im_eq_one_of_re_eq_one
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r)
    (hs : (firstOldArcLocal r hr s).1.re = 1) :
    |(firstOldArcLocal r hr s).1.im| = 1 := by
  rcases (firstOldArcLocal_re_eq_one_iff_endpoint r hr s).mp hs with h | h
  · have hs0 : s = ⟨0, by constructor <;> positivity⟩ := Subtype.ext h
    subst s
    rw [firstOldArcLocal_zero_im]
    norm_num
  · have hsr : s = ⟨r, by simp⟩ := Subtype.ext h
    subst s
    rw [firstOldArcLocal_last_im]
    norm_num
theorem finalOldArcLocal_mem_boundary
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArcLocal l hl s).1 ∈ boundary := by
  rw [finalOldArcLocal_apply]
  change
    maxAbs
      (cellSquareHomeomorph (finalSideBoundaryHomeomorph l hl)
        (PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * s.1 / (l + 1))))).1 = 1
  rw [cellSquareHomeomorph_ofCircle]
  exact
    (finalSideBoundaryHomeomorph l hl
      (Circle.exp (2 * Real.pi * s.1 / (l + 1)))).property
theorem firstOldArcLocal_mem_boundary
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArcLocal r hr s).1 ∈ boundary := by
  rw [firstOldArcLocal_apply]
  change
    maxAbs
      (cellSquareHomeomorph (firstSideBoundaryHomeomorph r hr)
        (PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1))))).1 = 1
  rw [cellSquareHomeomorph_ofCircle]
  exact
    (firstSideBoundaryHomeomorph r hr
      (Circle.exp
        (2 * Real.pi * (1 + s.1) / (r + 1)))).property
theorem leftPlacement_mem_boundary_of_mem_boundary
    (z : square) (hz : z.1 ∈ boundary)
    (hseam : z.1.re = 1 → |z.1.im| = 1) :
    (leftPlacement z).1 ∈ boundary := by
  change maxAbs (leftPlacement z).1 = 1
  apply le_antisymm (leftPlacement z).2
  change 1 ≤ max |(z.1.re - 1) / 2| |z.1.im|
  change max |z.1.re| |z.1.im| = 1 at hz
  rcases le_total |z.1.re| |z.1.im| with hle | hle
  · have him : |z.1.im| = 1 := by
      rw [max_eq_right hle] at hz
      exact hz
    rw [him]
    exact le_max_right _ _
  · have hreAbs : |z.1.re| = 1 := by
      rw [max_eq_left hle] at hz
      exact hz
    rcases eq_or_eq_neg_of_abs_eq (by simpa using hreAbs) with hre | hre
    · have him := hseam hre
      rw [him]
      exact le_max_right _ _
    · have hre' : z.1.re = -1 := by simpa using hre
      rw [hre']
      norm_num
theorem rightPlacement_mem_boundary_of_mem_boundary
    (z : square) (hz : z.1 ∈ boundary)
    (hseam : z.1.re = 1 → |z.1.im| = 1) :
    (rightPlacement z).1 ∈ boundary := by
  change maxAbs (rightPlacement z).1 = 1
  apply le_antisymm (rightPlacement z).2
  change 1 ≤ max |(1 - z.1.re) / 2| |z.1.im|
  change max |z.1.re| |z.1.im| = 1 at hz
  rcases le_total |z.1.re| |z.1.im| with hle | hle
  · have him : |z.1.im| = 1 := by
      rw [max_eq_right hle] at hz
      exact hz
    rw [him]
    exact le_max_right _ _
  · have hreAbs : |z.1.re| = 1 := by
      rw [max_eq_left hle] at hz
      exact hz
    rcases eq_or_eq_neg_of_abs_eq (by simpa using hreAbs) with hre | hre
    · have him := hseam hre
      rw [him]
      exact le_max_right _ _
    · have hre' : z.1.re = -1 := by simpa using hre
      rw [hre']
      norm_num
noncomputable def finalOldArc
    (l : ℕ) (hl : 0 < l) : C(Set.Icc (0 : ℝ) l, boundary) where
  toFun s :=
    ⟨(leftPlacement (finalOldArcLocal l hl s)).1,
      leftPlacement_mem_boundary_of_mem_boundary
        (finalOldArcLocal l hl s)
        (finalOldArcLocal_mem_boundary l hl s)
        (finalOldArcLocal_abs_im_eq_one_of_re_eq_one l hl s)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun s : Set.Icc (0 : ℝ) l ↦
      (leftPlacement (finalOldArcLocal l hl s)).1)
    exact continuous_subtype_val.comp
      (leftPlacement.continuous.comp
        (finalOldArcLocal l hl).continuous)
noncomputable def firstOldArc
    (r : ℕ) (hr : 0 < r) : C(Set.Icc (0 : ℝ) r, boundary) where
  toFun s :=
    ⟨(rightPlacement (firstOldArcLocal r hr s)).1,
      rightPlacement_mem_boundary_of_mem_boundary
        (firstOldArcLocal r hr s)
        (firstOldArcLocal_mem_boundary r hr s)
        (firstOldArcLocal_abs_im_eq_one_of_re_eq_one r hr s)⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous (fun s : Set.Icc (0 : ℝ) r ↦
      (rightPlacement (firstOldArcLocal r hr s)).1)
    exact continuous_subtype_val.comp
      (rightPlacement.continuous.comp
        (firstOldArcLocal r hr).continuous)
@[simp]
theorem finalOldArc_val
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArc l hl s).1 =
      (leftPlacement (finalOldArcLocal l hl s)).1 :=
  rfl
theorem firstOldArc_val
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArc r hr s).1 =
      (rightPlacement (firstOldArcLocal r hr s)).1 :=
  rfl
theorem finalOldArc_zero_re (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨0, by constructor <;> positivity⟩).1.re = 0 := by
  rw [finalOldArc_val, leftPlacement_re]
  rw [(finalOldArcLocal_re_eq_one_iff_endpoint l hl _).2 (Or.inl rfl)]
  norm_num
theorem finalOldArc_zero_im (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨0, by constructor <;> positivity⟩).1.im = 1 := by
  exact finalOldArcLocal_zero_im l hl
theorem finalOldArc_last_re (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨l, by simp⟩).1.re = 0 := by
  rw [finalOldArc_val, leftPlacement_re]
  rw [(finalOldArcLocal_re_eq_one_iff_endpoint l hl _).2 (Or.inr rfl)]
  norm_num
theorem finalOldArc_last_im (l : ℕ) (hl : 0 < l) :
    (finalOldArc l hl ⟨l, by simp⟩).1.im = -1 := by
  exact finalOldArcLocal_last_im l hl
theorem firstOldArc_zero_re (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨0, by constructor <;> positivity⟩).1.re = 0 := by
  rw [firstOldArc_val, rightPlacement_re]
  rw [(firstOldArcLocal_re_eq_one_iff_endpoint r hr _).2 (Or.inl rfl)]
  norm_num
theorem firstOldArc_zero_im (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨0, by constructor <;> positivity⟩).1.im = -1 := by
  exact firstOldArcLocal_zero_im r hr
theorem firstOldArc_last_re (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨r, by simp⟩).1.re = 0 := by
  rw [firstOldArc_val, rightPlacement_re]
  rw [(firstOldArcLocal_re_eq_one_iff_endpoint r hr _).2 (Or.inr rfl)]
  norm_num
@[simp]
theorem firstOldArc_last_im (r : ℕ) (hr : 0 < r) :
    (firstOldArc r hr ⟨r, by simp⟩).1.im = 1 := by
  exact firstOldArcLocal_last_im r hr
theorem finalOldArc_re_nonpos
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArc l hl s).1.re ≤ 0 :=
  leftPlacement_re_nonpos (finalOldArcLocal l hl s)
theorem firstOldArc_re_nonneg
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    0 ≤ (firstOldArc r hr s).1.re :=
  rightPlacement_re_nonneg (firstOldArcLocal r hr s)
theorem finalOldArc_re_eq_zero_iff_endpoint
    (l : ℕ) (hl : 0 < l) (s : Set.Icc (0 : ℝ) l) :
    (finalOldArc l hl s).1.re = 0 ↔
      s.1 = 0 ∨ s.1 = l := by
  rw [finalOldArc_val, leftPlacement_re]
  constructor
  · intro h
    apply (finalOldArcLocal_re_eq_one_iff_endpoint l hl s).mp
    linarith
  · intro h
    rw [(finalOldArcLocal_re_eq_one_iff_endpoint l hl s).2 h]
    norm_num
theorem firstOldArc_re_eq_zero_iff_endpoint
    (r : ℕ) (hr : 0 < r) (s : Set.Icc (0 : ℝ) r) :
    (firstOldArc r hr s).1.re = 0 ↔
      s.1 = 0 ∨ s.1 = r := by
  rw [firstOldArc_val, rightPlacement_re]
  constructor
  · intro h
    apply (firstOldArcLocal_re_eq_one_iff_endpoint r hr s).mp
    linarith
  · intro h
    rw [(firstOldArcLocal_re_eq_one_iff_endpoint r hr s).2 h]
    norm_num
theorem finalOldArc_injective
    (l : ℕ) (hl : 0 < l) :
    Function.Injective (finalOldArc l hl) := by
  intro s t hst
  have hplacement :
      leftPlacement (finalOldArcLocal l hl s) =
        leftPlacement (finalOldArcLocal l hl t) := by
    apply Subtype.ext
    exact congrArg (fun q : boundary ↦ q.1) hst
  have hlocal :
      finalOldArcLocal l hl s = finalOldArcLocal l hl t :=
    leftPlacement_injective hplacement
  have hcell :
      PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * s.1 / (l + 1))) =
        PolygonCell.ofCircle (l + 1)
          (Circle.exp (2 * Real.pi * t.1 / (l + 1))) := by
    apply (finalSideCellHomeomorph l hl).injective
    simpa only [finalOldArcLocal_apply] using hlocal
  have hexp :
      Circle.exp (2 * Real.pi * s.1 / (l + 1)) =
        Circle.exp (2 * Real.pi * t.1 / (l + 1)) := by
    apply Circle.ext
    exact congrArg PolygonCell.val hcell
  let b : ℝ := 2 * Real.pi * l / (l + 1)
  have hb : b < 2 * Real.pi := by
    dsimp [b]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < l + 1)]
    nlinarith [Real.pi_pos]
  have hsMem :
      2 * Real.pi * s.1 / (l + 1) ∈ Set.Icc (0 : ℝ) b := by
    dsimp [b]
    constructor
    · exact div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) s.2.1)
        (by positivity)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [s.2.2, Real.pi_pos]
  have htMem :
      2 * Real.pi * t.1 / (l + 1) ∈ Set.Icc (0 : ℝ) b := by
    dsimp [b]
    constructor
    · exact div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) t.2.1)
        (by positivity)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [t.2.2, Real.pi_pos]
  have hangle :=
    Circle.exp_injOn_Icc (a := 0) (b := b) (by simpa using hb)
      hsMem htMem hexp
  apply Subtype.ext
  have hfactor : 0 < 2 * Real.pi / (l + 1 : ℝ) := by positivity
  have hsform :
      2 * Real.pi * s.1 / (l + 1) =
        (2 * Real.pi / (l + 1)) * s.1 := by ring
  have htform :
      2 * Real.pi * t.1 / (l + 1) =
        (2 * Real.pi / (l + 1)) * t.1 := by ring
  rw [hsform, htform] at hangle
  exact (mul_left_cancel₀ hfactor.ne' hangle)
theorem firstOldArc_injective
    (r : ℕ) (hr : 0 < r) :
    Function.Injective (firstOldArc r hr) := by
  intro s t hst
  have hplacement :
      rightPlacement (firstOldArcLocal r hr s) =
        rightPlacement (firstOldArcLocal r hr t) := by
    apply Subtype.ext
    exact congrArg (fun q : boundary ↦ q.1) hst
  have hlocal :
      firstOldArcLocal r hr s = firstOldArcLocal r hr t :=
    rightPlacement_injective hplacement
  have hcell :
      PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + s.1) / (r + 1))) =
        PolygonCell.ofCircle (r + 1)
          (Circle.exp
            (2 * Real.pi * (1 + t.1) / (r + 1))) := by
    apply (firstSideCellHomeomorph r hr).injective
    simpa only [firstOldArcLocal_apply] using hlocal
  have hexp :
      Circle.exp
          (2 * Real.pi * (1 + s.1) / (r + 1)) =
        Circle.exp
          (2 * Real.pi * (1 + t.1) / (r + 1)) := by
    apply Circle.ext
    exact congrArg PolygonCell.val hcell
  let a : ℝ := 2 * Real.pi / (r + 1)
  have hab : 2 * Real.pi - a < 2 * Real.pi := by
    dsimp [a]
    have : 0 < 2 * Real.pi / (r + 1 : ℝ) := by positivity
    linarith
  have hsMem :
      2 * Real.pi * (1 + s.1) / (r + 1) ∈
        Set.Icc a (2 * Real.pi) := by
    dsimp [a]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [s.2.1, Real.pi_pos]
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < r + 1)]
      nlinarith [s.2.2, Real.pi_pos]
  have htMem :
      2 * Real.pi * (1 + t.1) / (r + 1) ∈
        Set.Icc a (2 * Real.pi) := by
    dsimp [a]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [t.2.1, Real.pi_pos]
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < r + 1)]
      nlinarith [t.2.2, Real.pi_pos]
  have hangle :=
    Circle.exp_injOn_Icc (a := a) (b := 2 * Real.pi) hab
      hsMem htMem hexp
  apply Subtype.ext
  have hfactor : 0 < 2 * Real.pi / (r + 1 : ℝ) := by positivity
  have hsform :
      2 * Real.pi * (1 + s.1) / (r + 1) =
        (2 * Real.pi / (r + 1)) * (1 + s.1) := by ring
  have htform :
      2 * Real.pi * (1 + t.1) / (r + 1) =
        (2 * Real.pi / (r + 1)) * (1 + t.1) := by ring
  rw [hsform, htform] at hangle
  have hsum :
      (1 : ℝ) + s.1 = 1 + t.1 :=
    mul_left_cancel₀ hfactor.ne' hangle
  linarith
noncomputable def leftPerimeter (z : boundary) : ℝ :=
  -z.1.re + (1 - z.1.im) / 2 + (1 - z.1.im) * (1 + z.1.re)
theorem continuous_leftPerimeter : Continuous leftPerimeter := by
  unfold leftPerimeter
  fun_prop
theorem boundary_left_cases (z : boundary) (hz : z.1.re ≤ 0) :
    z.1.re = -1 ∨ z.1.im = 1 ∨ z.1.im = -1 := by
  have hzBoundary := z.property
  change max |z.1.re| |z.1.im| = 1 at hzBoundary
  rcases (max_eq_iff.mp hzBoundary) with hre | him
  · rcases eq_or_eq_neg_of_abs_eq hre.1 with hrePos | hreNeg
    · exfalso
      linarith
    · exact Or.inl hreNeg
  · rcases eq_or_eq_neg_of_abs_eq him.1 with himPos | himNeg
    · exact Or.inr (Or.inl himPos)
    · exact Or.inr (Or.inr himNeg)
theorem boundary_right_cases (z : boundary) (hz : 0 ≤ z.1.re) :
    z.1.re = 1 ∨ z.1.im = 1 ∨ z.1.im = -1 := by
  have hzBoundary := z.property
  change max |z.1.re| |z.1.im| = 1 at hzBoundary
  rcases (max_eq_iff.mp hzBoundary) with hre | him
  · rcases eq_or_eq_neg_of_abs_eq hre.1 with hrePos | hreNeg
    · exact Or.inl hrePos
    · exfalso
      linarith
  · rcases eq_or_eq_neg_of_abs_eq him.1 with himPos | himNeg
    · exact Or.inr (Or.inl himPos)
    · exact Or.inr (Or.inr himNeg)
theorem leftPerimeter_mem_Icc
    (z : boundary) (hz : z.1.re ≤ 0) :
    leftPerimeter z ∈ Set.Icc (0 : ℝ) 3 := by
  have hre := abs_re_le_maxAbs z.1
  have him := abs_im_le_maxAbs z.1
  rw [z.property] at hre him
  rw [abs_le] at hre him
  rcases boundary_left_cases z hz with hzLeft | hzTop | hzBottom
  · simp only [leftPerimeter, hzLeft]
    constructor <;> linarith
  · simp only [leftPerimeter, hzTop]
    constructor <;> linarith
  · simp only [leftPerimeter, hzBottom]
    constructor <;> linarith
theorem leftPerimeter_injective
    {z w : boundary} (hz : z.1.re ≤ 0) (hw : w.1.re ≤ 0)
    (hzw : leftPerimeter z = leftPerimeter w) :
    z = w := by
  have hzRe := abs_re_le_maxAbs z.1
  have hzIm := abs_im_le_maxAbs z.1
  have hwRe := abs_re_le_maxAbs w.1
  have hwIm := abs_im_le_maxAbs w.1
  rw [z.property] at hzRe hzIm
  rw [w.property] at hwRe hwIm
  rw [abs_le] at hzRe hzIm hwRe hwIm
  rcases boundary_left_cases z hz with hzLeft | hzTop | hzBottom
  · rcases boundary_left_cases w hw with hwLeft | hwTop | hwBottom
    · apply Subtype.ext
      apply Complex.ext
      · linarith
      · simp only [leftPerimeter, hzLeft, hwLeft] at hzw
        linarith
    · simp only [leftPerimeter, hzLeft, hwTop] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
    · simp only [leftPerimeter, hzLeft, hwBottom] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
  · rcases boundary_left_cases w hw with hwLeft | hwTop | hwBottom
    · simp only [leftPerimeter, hzTop, hwLeft] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
    · apply Subtype.ext
      apply Complex.ext
      · simp only [leftPerimeter, hzTop, hwTop] at hzw
        linarith
      · linarith
    · exfalso
      simp only [leftPerimeter, hzTop, hwBottom] at hzw
      linarith
  · rcases boundary_left_cases w hw with hwLeft | hwTop | hwBottom
    · simp only [leftPerimeter, hzBottom, hwLeft] at hzw
      apply Subtype.ext
      apply Complex.ext
      · linarith
      · linarith
    · exfalso
      simp only [leftPerimeter, hzBottom, hwTop] at hzw
      linarith
    · apply Subtype.ext
      apply Complex.ext
      · simp only [leftPerimeter, hzBottom, hwBottom] at hzw
        linarith
      · linarith
noncomputable def rightPerimeter (z : boundary) : ℝ :=
  leftPerimeter
    ⟨-z.1, by
      change maxAbs (-z.1) = 1
      have hzBoundary := z.property
      change maxAbs z.1 = 1 at hzBoundary
      simpa only [maxAbs, Complex.neg_re, Complex.neg_im, abs_neg] using
        hzBoundary⟩
theorem continuous_rightPerimeter : Continuous rightPerimeter := by
  unfold rightPerimeter
  exact continuous_leftPerimeter.comp
    (continuous_induced_rng.2 continuous_subtype_val.neg)
theorem rightPerimeter_mem_Icc
    (z : boundary) (hz : 0 ≤ z.1.re) :
    rightPerimeter z ∈ Set.Icc (0 : ℝ) 3 := by
  apply leftPerimeter_mem_Icc
  change -z.1.re ≤ 0
  linarith
theorem rightPerimeter_injective
    {z w : boundary} (hz : 0 ≤ z.1.re) (hw : 0 ≤ w.1.re)
    (hzw : rightPerimeter z = rightPerimeter w) :
    z = w := by
  have hneg :
      (⟨-z.1, by
          change maxAbs (-z.1) = 1
          have hzBoundary := z.property
          change maxAbs z.1 = 1 at hzBoundary
          simpa only [maxAbs, Complex.neg_re, Complex.neg_im, abs_neg] using
            hzBoundary⟩ : boundary) =
        ⟨-w.1, by
          change maxAbs (-w.1) = 1
          have hwBoundary := w.property
          change maxAbs w.1 = 1 at hwBoundary
          simpa only [maxAbs, Complex.neg_re, Complex.neg_im, abs_neg] using
            hwBoundary⟩ := by
    apply leftPerimeter_injective
    · change -z.1.re ≤ 0
      linarith
    · change -w.1.re ≤ 0
      linarith
    · exact hzw
  apply Subtype.ext
  have := congrArg (fun q : boundary ↦ q.1) hneg
  dsimp at this
  exact neg_injective this
@[simp]
theorem leftPerimeter_finalOldArc_zero (l : ℕ) (hl : 0 < l) :
    leftPerimeter
        (finalOldArc l hl ⟨0, by constructor <;> positivity⟩) =
      0 := by
  unfold leftPerimeter
  rw [finalOldArc_zero_re, finalOldArc_zero_im]
  norm_num
@[simp]
theorem leftPerimeter_finalOldArc_last (l : ℕ) (hl : 0 < l) :
    leftPerimeter (finalOldArc l hl ⟨l, by simp⟩) = 3 := by
  unfold leftPerimeter
  rw [finalOldArc_last_re, finalOldArc_last_im]
  norm_num
@[simp]
theorem rightPerimeter_firstOldArc_zero (r : ℕ) (hr : 0 < r) :
    rightPerimeter
        (firstOldArc r hr ⟨0, by constructor <;> positivity⟩) =
      0 := by
  unfold rightPerimeter leftPerimeter
  simp only [Complex.neg_re, Complex.neg_im]
  rw [firstOldArc_zero_re, firstOldArc_zero_im]
  norm_num
@[simp]
theorem rightPerimeter_firstOldArc_last (r : ℕ) (hr : 0 < r) :
    rightPerimeter (firstOldArc r hr ⟨r, by simp⟩) = 3 := by
  unfold rightPerimeter leftPerimeter
  simp only [Complex.neg_re, Complex.neg_im]
  rw [firstOldArc_last_re, firstOldArc_last_im]
  norm_num
theorem exists_finalOldArc_of_re_nonpos
    (l : ℕ) (hl : 0 < l) (z : boundary) (hz : z.1.re ≤ 0) :
    ∃ s : Set.Icc (0 : ℝ) l, finalOldArc l hl s = z := by
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) l) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let perimeter : Set.Icc (0 : ℝ) l → ℝ :=
    fun s ↦ leftPerimeter (finalOldArc l hl s)
  have hcontinuous : Continuous perimeter :=
    continuous_leftPerimeter.comp (finalOldArc l hl).continuous
  have hzRange : leftPerimeter z ∈ Set.range perimeter := by
    apply (intermediate_value_univ
      (⟨0, by constructor <;> positivity⟩ : Set.Icc (0 : ℝ) l)
      ⟨l, by simp⟩ hcontinuous)
    simpa only [perimeter, leftPerimeter_finalOldArc_zero,
      leftPerimeter_finalOldArc_last] using leftPerimeter_mem_Icc z hz
  rcases hzRange with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  apply leftPerimeter_injective (finalOldArc_re_nonpos l hl s) hz
  exact hs
theorem exists_firstOldArc_of_re_nonneg
    (r : ℕ) (hr : 0 < r) (z : boundary) (hz : 0 ≤ z.1.re) :
    ∃ s : Set.Icc (0 : ℝ) r, firstOldArc r hr s = z := by
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) r) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let perimeter : Set.Icc (0 : ℝ) r → ℝ :=
    fun s ↦ rightPerimeter (firstOldArc r hr s)
  have hcontinuous : Continuous perimeter :=
    continuous_rightPerimeter.comp (firstOldArc r hr).continuous
  have hzRange : rightPerimeter z ∈ Set.range perimeter := by
    apply (intermediate_value_univ
      (⟨0, by constructor <;> positivity⟩ : Set.Icc (0 : ℝ) r)
      ⟨r, by simp⟩ hcontinuous)
    simpa only [perimeter, rightPerimeter_firstOldArc_zero,
      rightPerimeter_firstOldArc_last] using rightPerimeter_mem_Icc z hz
  rcases hzRange with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  apply rightPerimeter_injective (firstOldArc_re_nonneg r hr s) hz
  exact hs
def finalArcParameter (l r : ℕ) :
    Set.Icc (0 : ℝ) (l + r) → Set.Icc (0 : ℝ) l :=
  fun x ↦
    ⟨min x.1 l,
      ⟨le_min x.2.1 (Nat.cast_nonneg l), min_le_right _ _⟩⟩
theorem continuous_finalArcParameter (l r : ℕ) :
    Continuous (finalArcParameter l r) := by
  apply continuous_induced_rng.2
  exact continuous_subtype_val.min continuous_const
def firstArcParameter (l r : ℕ) :
    Set.Icc (0 : ℝ) (l + r) → Set.Icc (0 : ℝ) r :=
  fun x ↦
    ⟨max (x.1 - l) 0,
      ⟨le_max_right _ _,
        max_le
          (by
            have hx := x.2.2
            linarith)
          (Nat.cast_nonneg r)⟩⟩
theorem continuous_firstArcParameter (l r : ℕ) :
    Continuous (firstArcParameter l r) := by
  apply continuous_induced_rng.2
  exact
    (continuous_subtype_val.sub continuous_const).max continuous_const
theorem finalOldArc_last_eq_firstOldArc_zero
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    finalOldArc l hl ⟨l, by simp⟩ =
      firstOldArc r hr ⟨0, by constructor <;> positivity⟩ := by
  apply Subtype.ext
  apply Complex.ext
  · exact (finalOldArc_last_re l hl).trans
      (firstOldArc_zero_re r hr).symm
  · exact (finalOldArc_last_im l hl).trans
      (firstOldArc_zero_im r hr).symm
noncomputable def outerArc
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    C(Set.Icc (0 : ℝ) (l + r), boundary) where
  toFun x :=
    if x.1 ≤ l then
      finalOldArc l hl (finalArcParameter l r x)
    else
      firstOldArc r hr (firstArcParameter l r x)
  continuous_toFun := by
    apply Continuous.if_le
      ((finalOldArc l hl).continuous.comp
        (continuous_finalArcParameter l r))
      ((firstOldArc r hr).continuous.comp
        (continuous_firstArcParameter l r))
      continuous_subtype_val continuous_const
    intro x hx
    have hxValue : x.1 = l := hx
    have hfinal :
        finalArcParameter l r x =
          (⟨l, by simp⟩ : Set.Icc (0 : ℝ) l) := by
      apply Subtype.ext
      simp [finalArcParameter, hxValue]
    have hfirst :
        firstArcParameter l r x =
          (⟨0, by constructor <;> positivity⟩ :
            Set.Icc (0 : ℝ) r) := by
      apply Subtype.ext
      simp [firstArcParameter, hxValue]
    simpa only [Function.comp_apply, hfinal, hfirst] using
      finalOldArc_last_eq_firstOldArc_zero l r hl hr
theorem outerArc_apply_of_le
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : Set.Icc (0 : ℝ) (l + r)) (hx : x.1 ≤ l) :
    outerArc l r hl hr x =
      finalOldArc l hl
        ⟨x.1, ⟨x.2.1, hx⟩⟩ := by
  change
    (if x.1 ≤ l then
      finalOldArc l hl (finalArcParameter l r x)
    else
      firstOldArc r hr (firstArcParameter l r x)) = _
  rw [if_pos hx]
  apply congrArg (finalOldArc l hl)
  apply Subtype.ext
  simp [finalArcParameter, min_eq_left hx]
theorem outerArc_apply_of_not_le
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : Set.Icc (0 : ℝ) (l + r)) (hx : ¬x.1 ≤ l) :
    outerArc l r hl hr x =
      firstOldArc r hr
        ⟨x.1 - l,
          ⟨by linarith,
            by
              have hxUpper := x.2.2
              linarith⟩⟩ := by
  change
    (if x.1 ≤ l then
      finalOldArc l hl (finalArcParameter l r x)
    else
      firstOldArc r hr (firstArcParameter l r x)) = _
  rw [if_neg hx]
  apply congrArg (firstOldArc r hr)
  apply Subtype.ext
  simp [firstArcParameter, max_eq_left (by linarith : 0 ≤ x.1 - l)]
@[simp]
theorem outerArc_zero
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨0, by constructor <;> positivity⟩ =
      finalOldArc l hl
        ⟨0, by constructor <;> positivity⟩ := by
  apply outerArc_apply_of_le
  positivity
@[simp]
theorem outerArc_split
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨l, by
          constructor
          · exact Nat.cast_nonneg l
          · have _hrNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
            linarith⟩ =
      finalOldArc l hl ⟨l, by simp⟩ := by
  apply outerArc_apply_of_le
  rfl
@[simp]
theorem outerArc_last
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨l + r, by
          constructor
          · positivity
          · rfl⟩ =
      firstOldArc r hr ⟨r, by simp⟩ := by
  rw [outerArc_apply_of_not_le]
  · congr 1
    apply Subtype.ext
    push_cast
    ring
  · have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
    push_cast
    linarith
theorem outerArc_endpoints
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    outerArc l r hl hr
        ⟨0, by constructor <;> positivity⟩ =
      outerArc l r hl hr
        ⟨l + r, by
          constructor
          · exact add_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg r)
          · rfl⟩ := by
  rw [outerArc_zero, outerArc_last]
  apply Subtype.ext
  apply Complex.ext
  · exact (finalOldArc_zero_re l hl).trans
      (firstOldArc_last_re r hr).symm
  · exact (finalOldArc_zero_im l hl).trans
      (firstOldArc_last_im r hr).symm
theorem outerArc_surjective
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    Function.Surjective (outerArc l r hl hr) := by
  intro z
  rcases le_total z.1.re 0 with hzLeft | hzRight
  · obtain ⟨s, hs⟩ := exists_finalOldArc_of_re_nonpos l hl z hzLeft
    let x : Set.Icc (0 : ℝ) (l + r) :=
      ⟨s.1, ⟨s.2.1, s.2.2.trans (by
        have _hrNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith)⟩⟩
    refine ⟨x, ?_⟩
    rw [outerArc_apply_of_le l r hl hr x s.2.2]
    simpa only [x] using hs
  · obtain ⟨s, hs⟩ := exists_firstOldArc_of_re_nonneg r hr z hzRight
    let x : Set.Icc (0 : ℝ) (l + r) :=
      ⟨l + s.1, by
        constructor
        · exact add_nonneg (Nat.cast_nonneg l) s.2.1
        · linarith [s.2.2]⟩
    refine ⟨x, ?_⟩
    by_cases hsZero : s.1 = 0
    · have hxValue : x.1 = l := by
        dsimp [x]
        linarith
      have hx :
          x = (⟨l, by
            constructor
            · exact Nat.cast_nonneg l
            · have _hrNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
              linarith⟩ :
            Set.Icc (0 : ℝ) (l + r)) :=
        Subtype.ext hxValue
      have hsSubtype :
          s = (⟨0, by constructor <;> positivity⟩ :
            Set.Icc (0 : ℝ) r) :=
        Subtype.ext hsZero
      rw [hx, outerArc_split,
        finalOldArc_last_eq_firstOldArc_zero l r hl hr]
      rw [← hsSubtype]
      exact hs
    · have hxNot : ¬x.1 ≤ l := by
        dsimp [x]
        have hsPos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hsZero)
        linarith
      rw [outerArc_apply_of_not_le l r hl hr x hxNot]
      simpa only [x, add_sub_cancel_left] using hs
theorem outerArc_cross_endpoints
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : Set.Icc (0 : ℝ) (l + r))
    (hx : x.1 ≤ l) (hy : ¬y.1 ≤ l)
    (hxy : outerArc l r hl hr x = outerArc l r hl hr y) :
    x.1 = 0 ∧ y.1 = l + r := by
  let sx : Set.Icc (0 : ℝ) l :=
    ⟨x.1, ⟨x.2.1, hx⟩⟩
  let ty : Set.Icc (0 : ℝ) r :=
    ⟨y.1 - l,
      ⟨by linarith,
        by
          have hyUpper := y.2.2
          linarith⟩⟩
  have harc :
      finalOldArc l hl sx = firstOldArc r hr ty := by
    rw [outerArc_apply_of_le l r hl hr x hx,
      outerArc_apply_of_not_le l r hl hr y hy] at hxy
    simpa only [sx, ty] using hxy
  have hre :=
    congrArg (fun q : boundary ↦ q.1.re) harc
  have hsNonpos := finalOldArc_re_nonpos l hl sx
  have htNonneg := firstOldArc_re_nonneg r hr ty
  have hsZero : (finalOldArc l hl sx).1.re = 0 := by
    apply le_antisymm hsNonpos
    linarith
  have htZero : (firstOldArc r hr ty).1.re = 0 := by
    apply le_antisymm
    · linarith
    · exact htNonneg
  have hsEndpoint :=
    (finalOldArc_re_eq_zero_iff_endpoint l hl sx).mp hsZero
  have htEndpoint :=
    (firstOldArc_re_eq_zero_iff_endpoint r hr ty).mp htZero
  have htNotZero : ty.1 ≠ 0 := by
    intro ht
    apply hy
    dsimp [ty] at ht
    linarith
  have htLast : ty.1 = r :=
    htEndpoint.resolve_left htNotZero
  have hsNotLast : sx.1 ≠ l := by
    intro hsLast
    have hsEq :
        sx = (⟨l, by simp⟩ : Set.Icc (0 : ℝ) l) :=
      Subtype.ext hsLast
    have htEq :
        ty = (⟨r, by simp⟩ : Set.Icc (0 : ℝ) r) :=
      Subtype.ext htLast
    have him := congrArg (fun q : boundary ↦ q.1.im) harc
    rw [hsEq, htEq, finalOldArc_last_im, firstOldArc_last_im] at him
    norm_num at him
  have hsFirst : sx.1 = 0 :=
    hsEndpoint.resolve_right hsNotLast
  constructor
  · exact hsFirst
  · dsimp [ty] at htLast
    linarith
theorem outerArc_eq_imp_endpointIdent
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x y : Set.Icc (0 : ℝ) (l + r))
    (hxy : outerArc l r hl hr x = outerArc l r hl hr y) :
    x = y ∨
      (x.1 = 0 ∧ y.1 = l + r) ∨
      (x.1 = l + r ∧ y.1 = 0) := by
  by_cases hx : x.1 ≤ l
  · by_cases hy : y.1 ≤ l
    · left
      have hxy' := hxy
      rw [outerArc_apply_of_le l r hl hr x hx,
        outerArc_apply_of_le l r hl hr y hy] at hxy'
      have hparameters := finalOldArc_injective l hl hxy'
      apply Subtype.ext
      exact congrArg (fun q : Set.Icc (0 : ℝ) l ↦ q.1) hparameters
    · exact Or.inr (Or.inl
        (outerArc_cross_endpoints l r hl hr x y hx hy hxy))
  · by_cases hy : y.1 ≤ l
    · have hcross :=
        outerArc_cross_endpoints l r hl hr y x hy hx hxy.symm
      exact Or.inr (Or.inr ⟨hcross.2, hcross.1⟩)
    · left
      have hxy' := hxy
      rw [outerArc_apply_of_not_le l r hl hr x hx,
        outerArc_apply_of_not_le l r hl hr y hy] at hxy'
      have hparameters := firstOldArc_injective r hr hxy'
      have hvalues :=
        congrArg (fun q : Set.Icc (0 : ℝ) r ↦ q.1) hparameters
      apply Subtype.ext
      push_cast at hvalues ⊢
      linarith
section OuterBoundary
variable (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
variable [Fact (0 < (l + r : ℝ))]
def outerEndpointParameter :
    C(Set.Icc (0 : ℝ) (0 + (l + r)),
      Set.Icc (0 : ℝ) (l + r)) where
  toFun x :=
    ⟨x.1, by simpa only [zero_add] using x.2⟩
  continuous_toFun :=
    continuous_induced_rng.2 continuous_subtype_val
noncomputable def outerEndpointArc :
    C(Set.Icc (0 : ℝ) (0 + (l + r)), boundary) :=
  (outerArc l r hl hr).comp (outerEndpointParameter l r)
omit [Fact (0 < (l + r : ℝ))] in
@[simp]
theorem outerEndpointArc_apply
    (x : Set.Icc (0 : ℝ) (0 + (l + r))) :
    outerEndpointArc l r hl hr x =
      outerArc l r hl hr
        ⟨x.1, by simpa only [zero_add] using x.2⟩ :=
  rfl
theorem outerArc_endpointIdent
    (x y : Set.Icc (0 : ℝ) (0 + (l + r)))
    (hxy : AddCircle.EndpointIdent (l + r : ℝ) 0 x y) :
    outerEndpointArc l r hl hr x = outerEndpointArc l r hl hr y := by
  cases hxy
  rw [outerEndpointArc_apply, outerEndpointArc_apply]
  simpa only [zero_add] using outerArc_endpoints l r hl hr
noncomputable def outerBoundaryQuotMap :
    C(Quot (AddCircle.EndpointIdent (l + r : ℝ) 0), boundary) where
  toFun :=
    Quot.lift (outerEndpointArc l r hl hr)
      (outerArc_endpointIdent l r hl hr)
  continuous_toFun :=
    continuous_quot_lift (outerArc_endpointIdent l r hl hr)
      (outerEndpointArc l r hl hr).continuous
theorem outerBoundaryQuotMap_mk
    (x : Set.Icc (0 : ℝ) (0 + (l + r))) :
    outerBoundaryQuotMap l r hl hr (Quot.mk _ x) =
      outerEndpointArc l r hl hr x :=
  rfl
theorem outerBoundaryQuotMap_surjective :
    Function.Surjective (outerBoundaryQuotMap l r hl hr) := by
  intro z
  obtain ⟨x, hx⟩ := outerArc_surjective l r hl hr z
  let x' : Set.Icc (0 : ℝ) (0 + (l + r)) :=
    ⟨x.1, by simpa only [zero_add] using x.2⟩
  refine ⟨Quot.mk _ x', ?_⟩
  exact hx
theorem outerBoundaryQuotMap_injective :
    Function.Injective (outerBoundaryQuotMap l r hl hr) := by
  intro q₁ q₂ hq
  induction q₁ using Quot.inductionOn with
  | _ x =>
      induction q₂ using Quot.inductionOn with
      | _ y =>
          change
            outerEndpointArc l r hl hr x =
              outerEndpointArc l r hl hr y at hq
          let x' : Set.Icc (0 : ℝ) (l + r) :=
            ⟨x.1, by simpa only [zero_add] using x.2⟩
          let y' : Set.Icc (0 : ℝ) (l + r) :=
            ⟨y.1, by simpa only [zero_add] using y.2⟩
          have hq' :
              outerArc l r hl hr x' =
                outerArc l r hl hr y' :=
            hq
          rcases outerArc_eq_imp_endpointIdent l r hl hr x' y' hq' with
            hxy | hends | hends
          · have hvalues := congrArg Subtype.val hxy
            have : x = y := Subtype.ext hvalues
            subst y
            rfl
          · have hx :
                x =
                  (⟨0, by
                    constructor
                    · rfl
                    · positivity⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) :=
              Subtype.ext hends.1
            have hy :
                y =
                  (⟨0 + (l + r), by
                    constructor
                    · positivity
                    · rfl⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) := by
              apply Subtype.ext
              simpa only [zero_add] using hends.2
            rw [hx, hy]
            exact Quot.sound AddCircle.EndpointIdent.mk
          · have hx :
                x =
                  (⟨0 + (l + r), by
                    constructor
                    · positivity
                    · rfl⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) := by
              apply Subtype.ext
              simpa only [zero_add] using hends.1
            have hy :
                y =
                  (⟨0, by
                    constructor
                    · rfl
                    · positivity⟩ :
                    Set.Icc (0 : ℝ) (0 + (l + r))) :=
              Subtype.ext hends.2
            rw [hx, hy]
            exact (Quot.sound AddCircle.EndpointIdent.mk).symm
theorem outerBoundaryQuotMap_bijective :
    Function.Bijective (outerBoundaryQuotMap l r hl hr) :=
  ⟨outerBoundaryQuotMap_injective l r hl hr,
    outerBoundaryQuotMap_surjective l r hl hr⟩
noncomputable def outerBoundaryQuotHomeomorph :
    Quot (AddCircle.EndpointIdent (l + r : ℝ) 0) ≃ₜ boundary :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (outerBoundaryQuotMap l r hl hr)
      (outerBoundaryQuotMap_bijective l r hl hr))
    (outerBoundaryQuotMap l r hl hr).continuous
@[simp]
theorem outerBoundaryQuotHomeomorph_mk
    (x : Set.Icc (0 : ℝ) (0 + (l + r))) :
    outerBoundaryQuotHomeomorph l r hl hr (Quot.mk _ x) =
      outerEndpointArc l r hl hr x :=
  rfl
noncomputable def outerAddCircleHomeomorph :
    AddCircle (l + r : ℝ) ≃ₜ boundary := by
  letI : Fact (0 < (l + r : ℝ)) := ⟨by positivity⟩
  exact
    (AddCircle.homeoIccQuot (l + r : ℝ) 0).trans
      (outerBoundaryQuotHomeomorph l r hl hr)
noncomputable def outerBoundaryHomeomorph : Circle ≃ₜ boundary :=
  (AddCircle.homeomorphCircle
      (by positivity : (l + r : ℝ) ≠ 0)).symm.trans
    (outerAddCircleHomeomorph l r hl hr)
end OuterBoundary
theorem outerAddCircleHomeomorph_apply_of_mem_Ico
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Ico 0 (l + r : ℝ)) :
    outerAddCircleHomeomorph l r hl hr
        (x : AddCircle (l + r : ℝ)) =
      outerArc l r hl hr
        ⟨x, ⟨hx.1, hx.2.le⟩⟩ := by
  letI : Fact (0 < (l + r : ℝ)) := ⟨by positivity⟩
  unfold outerAddCircleHomeomorph
  simp only [Homeomorph.trans_apply]
  have hsource :
      (AddCircle.homeoIccQuot (l + r : ℝ) 0)
          (x : AddCircle (l + r : ℝ)) =
        Quot.mk _
          (⟨x, hx.1, by simpa only [zero_add] using hx.2.le⟩ :
            Set.Icc (0 : ℝ) (0 + (l + r))) := by
    change Quot.mk _
      (Set.inclusion Set.Ico_subset_Icc_self
        (AddCircle.equivIco (l + r : ℝ) 0
          (x : AddCircle (l + r : ℝ)))) = _
    rw [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe]
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    exact (toIcoMod_eq_self (Fact.out : 0 < (l + r : ℝ))).2
      (by simpa only [zero_add] using hx)
  rw [hsource, outerBoundaryQuotHomeomorph_mk,
    outerEndpointArc_apply]
theorem outerBoundaryHomeomorph_exp_of_mem_Ico
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Ico 0 (l + r : ℝ)) :
    outerBoundaryHomeomorph l r hl hr
        (Circle.exp (2 * Real.pi / (l + r) * x)) =
      outerArc l r hl hr
        ⟨x, ⟨hx.1, hx.2.le⟩⟩ := by
  have hperiod : (l + r : ℝ) ≠ 0 := by positivity
  rw [show
      Circle.exp (2 * Real.pi / (l + r) * x) =
        AddCircle.homeomorphCircle hperiod
          (x : AddCircle (l + r : ℝ)) by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]]
  unfold outerBoundaryHomeomorph
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  exact outerAddCircleHomeomorph_apply_of_mem_Ico l r hl hr x hx
theorem outerBoundaryHomeomorph_exp_of_mem_Icc
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (l + r : ℝ)) :
    outerBoundaryHomeomorph l r hl hr
        (Circle.exp (2 * Real.pi / (l + r) * x)) =
      outerArc l r hl hr ⟨x, hx⟩ := by
  by_cases hxLast : x = (l + r : ℝ)
  · subst x
    have hperiod : (l + r : ℝ) ≠ 0 := by positivity
    have hexp :
        Circle.exp
            (2 * Real.pi / (l + r : ℝ) * (l + r : ℝ)) =
          Circle.exp (2 * Real.pi / (l + r : ℝ) * 0) := by
      apply Circle.exp_eq_exp.mpr
      refine ⟨1, ?_⟩
      field_simp [hperiod]
      ring
    rw [hexp]
    rw [outerBoundaryHomeomorph_exp_of_mem_Ico
      l r hl hr 0 (by constructor <;> positivity)]
    exact outerArc_endpoints l r hl hr
  · apply outerBoundaryHomeomorph_exp_of_mem_Ico
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hxLast⟩
def polygonSideParameter {n : ℕ} (i : Fin n) (t : unitInterval) :
    Set.Icc (0 : ℝ) n :=
  ⟨(i : ℝ) + (t : ℝ), by
    constructor
    · exact add_nonneg (Nat.cast_nonneg i) t.property.1
    · have hi : (i : ℝ) + 1 ≤ n := by
        exact_mod_cast i.isLt
      linarith [t.property.2]⟩
def sourceSideParameter
    (l r : ℕ) (i : Fin (l + r)) (t : unitInterval) :
    Set.Icc (0 : ℝ) ((l : ℝ) + r) :=
  ⟨(i : ℝ) + (t : ℝ), by
    have h := (polygonSideParameter i t).2
    change
      0 ≤ (i : ℝ) + (t : ℝ) ∧
        (i : ℝ) + (t : ℝ) ≤ (l + r : ℕ) at h
    change
      0 ≤ (i : ℝ) + (t : ℝ) ∧
        (i : ℝ) + (t : ℝ) ≤ (l : ℝ) + r
    simpa only [Nat.cast_add] using h⟩
noncomputable def sourceCellHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    PolygonCell (l + r) ≃ₜ square :=
  cellSquareHomeomorph (outerBoundaryHomeomorph l r hl hr)
theorem sourceCellHomeomorph_ofCircle_exp
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (l + r : ℝ)) :
    sourceCellHomeomorph l r hl hr
        (PolygonCell.ofCircle (l + r)
          (Circle.exp (2 * Real.pi / (l + r) * x))) =
      boundaryInclusion (outerArc l r hl hr ⟨x, hx⟩) := by
  rw [sourceCellHomeomorph, cellSquareHomeomorph_ofCircle,
    outerBoundaryHomeomorph_exp_of_mem_Icc]
theorem sourceCellHomeomorph_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin (l + r)) (t : unitInterval) :
    sourceCellHomeomorph l r hl hr (PolygonCell.side i t) =
      boundaryInclusion
        (outerArc l r hl hr (sourceSideParameter l r i t)) := by
  change
    sourceCellHomeomorph l r hl hr
        (PolygonCell.ofCircle (l + r)
          (Circle.exp (PolygonCell.sideAngle i t))) = _
  have hangle :
      PolygonCell.sideAngle i t =
        2 * Real.pi / (l + r : ℝ) *
          ((i : ℝ) + (t : ℝ)) := by
    unfold PolygonCell.sideAngle
    push_cast
    ring
  rw [hangle]
  exact sourceCellHomeomorph_ofCircle_exp l r hl hr
    ((i : ℝ) + (t : ℝ)) (sourceSideParameter l r i t).2
theorem boundaryInclusion_finalOldArc_polygonSide
    (l : ℕ) (hl : 0 < l) (i : Fin l) (t : unitInterval) :
    boundaryInclusion
        (finalOldArc l hl (polygonSideParameter i t)) =
      leftPlacement
        (finalSideCellHomeomorph l hl
          (PolygonCell.side (Fin.castAdd 1 i) t)) := by
  apply Subtype.ext
  change
    (leftPlacement
        (finalOldArcLocal l hl (polygonSideParameter i t))).1 =
      (leftPlacement
        (finalSideCellHomeomorph l hl
          (PolygonCell.side (Fin.castAdd 1 i) t))).1
  apply congrArg Subtype.val
  apply congrArg leftPlacement
  rw [finalOldArcLocal_apply, PolygonCell.side]
  apply congrArg (finalSideCellHomeomorph l hl)
  apply PolygonCell.ext
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply congrArg Circle.exp
  unfold PolygonCell.sideAngle polygonSideParameter
  simp only [Fin.val_castAdd]
  push_cast
  ring
theorem boundaryInclusion_firstOldArc_polygonSide
    (r : ℕ) (hr : 0 < r) (i : Fin r) (t : unitInterval) :
    boundaryInclusion
        (firstOldArc r hr (polygonSideParameter i t)) =
      rightPlacement
        (firstSideCellHomeomorph r hr
          (PolygonCell.side (i.addNat 1) t)) := by
  apply Subtype.ext
  change
    (rightPlacement
        (firstOldArcLocal r hr (polygonSideParameter i t))).1 =
      (rightPlacement
        (firstSideCellHomeomorph r hr
          (PolygonCell.side (i.addNat 1) t))).1
  apply congrArg Subtype.val
  apply congrArg rightPlacement
  rw [firstOldArcLocal_apply, PolygonCell.side]
  apply congrArg (firstSideCellHomeomorph r hr)
  apply PolygonCell.ext
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply congrArg Circle.exp
  unfold PolygonCell.sideAngle polygonSideParameter
  simp only [Fin.val_addNat]
  push_cast
  ring
theorem outerArc_source_left_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin l) (t : unitInterval) :
    outerArc l r hl hr
        (sourceSideParameter l r (Fin.castAdd r i) t) =
      finalOldArc l hl (polygonSideParameter i t) := by
  have hx :
      (sourceSideParameter l r (Fin.castAdd r i) t).1 ≤ l := by
    change (i : ℝ) + (t : ℝ) ≤ l
    exact (polygonSideParameter i t).2.2
  rw [outerArc_apply_of_le l r hl hr _ hx]
  apply congrArg (finalOldArc l hl)
  apply Subtype.ext
  rfl
theorem outerArc_source_right_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin r) (t : unitInterval) :
    outerArc l r hl hr
        (sourceSideParameter l r (Fin.natAdd l i) t) =
      firstOldArc r hr (polygonSideParameter i t) := by
  let x :=
    sourceSideParameter l r (Fin.natAdd l i) t
  let s := polygonSideParameter i t
  by_cases hsZero : s.1 = 0
  · have hxLe : x.1 ≤ l := by
      dsimp [x, sourceSideParameter, s, polygonSideParameter] at hsZero ⊢
      simp only [Nat.cast_add]
      linarith
    rw [outerArc_apply_of_le l r hl hr x hxLe]
    have hxLast :
        (⟨x.1, ⟨x.2.1, hxLe⟩⟩ : Set.Icc (0 : ℝ) l) =
          ⟨l, by simp⟩ := by
      apply Subtype.ext
      dsimp [x, sourceSideParameter, s, polygonSideParameter] at hsZero ⊢
      simp only [Nat.cast_add]
      linarith
    rw [hxLast, finalOldArc_last_eq_firstOldArc_zero l r hl hr]
    apply congrArg (firstOldArc r hr)
    apply Subtype.ext
    exact hsZero.symm
  · have hsPos : 0 < s.1 :=
      lt_of_le_of_ne s.2.1 (Ne.symm hsZero)
    have hxNot : ¬x.1 ≤ l := by
      dsimp [x, sourceSideParameter, s, polygonSideParameter] at hsPos ⊢
      simp only [Nat.cast_add]
      linarith
    rw [outerArc_apply_of_not_le l r hl hr x hxNot]
    apply congrArg (firstOldArc r hr)
    apply Subtype.ext
    dsimp [x, sourceSideParameter, s, polygonSideParameter]
    simp only [Nat.cast_add]
    ring
theorem sourceCellHomeomorph_left_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin l) (t : unitInterval) :
    sourceCellHomeomorph l r hl hr
        (PolygonCell.side (Fin.castAdd r i) t) =
      leftPlacement
        (finalSideCellHomeomorph l hl
          (PolygonCell.side (Fin.castAdd 1 i) t)) := by
  rw [sourceCellHomeomorph_side,
    outerArc_source_left_side,
    boundaryInclusion_finalOldArc_polygonSide]
theorem sourceCellHomeomorph_right_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin r) (t : unitInterval) :
    sourceCellHomeomorph l r hl hr
        (PolygonCell.side (Fin.natAdd l i) t) =
      rightPlacement
        (firstSideCellHomeomorph r hr
          (PolygonCell.side (i.addNat 1) t)) := by
  rw [sourceCellHomeomorph_side,
    outerArc_source_right_side,
    boundaryInclusion_firstOldArc_polygonSide]
@[simp]
theorem paramChildGluingHomeomorph_mk_inl
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (l + 1)) :
    paramChildGluingHomeomorph l r hl hr
        (@Quotient.mk'' (ChildPair l r)
          (paramChildSeamSetoid l r) (.inl z)) =
      leftPlacement (finalSideCellHomeomorph l hl z) :=
  rfl
@[simp]
theorem paramChildGluingHomeomorph_mk_inr
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (z : PolygonCell (r + 1)) :
    paramChildGluingHomeomorph l r hl hr
        (@Quotient.mk'' (ChildPair l r)
          (paramChildSeamSetoid l r) (.inr z)) =
      rightPlacement (firstSideCellHomeomorph r hr z) :=
  rfl
noncomputable def sourceChildGluingHomeomorph
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    PolygonCell (l + r) ≃ₜ ParamChildGluing l r :=
  (sourceCellHomeomorph l r hl hr).trans
    (paramChildGluingHomeomorph l r hl hr).symm
theorem sourceChildGluingHomeomorph_left_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin l) (t : unitInterval) :
    sourceChildGluingHomeomorph l r hl hr
        (PolygonCell.side (Fin.castAdd r i) t) =
      @Quotient.mk'' (ChildPair l r)
        (paramChildSeamSetoid l r)
        (.inl (PolygonCell.side (Fin.castAdd 1 i) t)) := by
  apply (paramChildGluingHomeomorph l r hl hr).injective
  rw [sourceChildGluingHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply,
    paramChildGluingHomeomorph_mk_inl,
    sourceCellHomeomorph_left_side]
theorem sourceChildGluingHomeomorph_right_side
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (i : Fin r) (t : unitInterval) :
    sourceChildGluingHomeomorph l r hl hr
        (PolygonCell.side (Fin.natAdd l i) t) =
      @Quotient.mk'' (ChildPair l r)
        (paramChildSeamSetoid l r)
        (.inr (PolygonCell.side (i.addNat 1) t)) := by
  apply (paramChildGluingHomeomorph l r hl hr).injective
  rw [sourceChildGluingHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply,
    paramChildGluingHomeomorph_mk_inr,
    sourceCellHomeomorph_right_side]
end DiskSquare
end LeanEval.Topology.ClassificationOfSurfaces
end

open Set
namespace PoincareWholeFamily
def Goal : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  ∀ w : List (List (ℕ × Bool)), w ≠ [] → (∀ u ∈ w, u.length = 3) →
      (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) →
      (∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
        ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j) →
    ∃ v : List (ℕ × Bool), v ≠ [] ∧ (∀ e, (v.filter (fun k => k.1 == e)).length ≤ 2) ∧ Nonempty (P w ≃ₜ Q v)

end PoincareWholeFamily


/-!
# Induct on the number of faces

Merging faces leaves at least three outer sides on every surviving face. The final
single face drops its now redundant face coordinate.
-/
open Set
namespace PoincarePeel

/-- A presentation with only one face is the quotient of that single marked disk. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  ∀ u : List (ℕ × Bool), Nonempty (P [u] ≃ₜ Q u)

/-- Fuse two adjacent polygons while keeping every surviving face and side identification. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ w, Valid w → 1 < w.length →
    ∃ v, v.length < w.length ∧ Valid v ∧ Nonempty (P w ≃ₜ P v)

theorem main : H1 → H2 → PoincareWholeFamily.Goal := by
  intro single merge
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  have finish (w : List (List (ℕ × Bool))) (hw : Valid w) :
      ∃ v : List (ℕ × Bool), v ≠ [] ∧ (∀ e, (v.filter (fun k => k.1 == e)).length ≤ 2) ∧ Nonempty (P w ≃ₜ Q v) := by
    induction w using (measure List.length).wf.induction with
    | h w ih =>
      by_cases hm : 1<w.length
      · obtain ⟨v,hlt,hv,⟨E⟩⟩ := merge w hw hm
        obtain ⟨u,hu,hcu,⟨g⟩⟩ := ih v hlt hv
        exact ⟨u,hu,hcu,⟨E.trans g⟩⟩
      · obtain ⟨hne,hge,hce,_⟩ := hw
        rcases w with _|⟨u,w⟩
        · contradiction
        · rcases w with _|⟨t,w⟩
          · refine ⟨u,?_,?_,single u⟩
            · have hg := hge u (by simp)
              intro hh
              simp [hh] at hg
            · simpa using hce
          · simp at hm
  intro w hw htr hc hd
  exact finish w ⟨hw,fun u hu => (htr u hu).ge,hc,hd⟩

end PoincarePeel

/-!
# Expose one common edge and fuse its polygon disks

A shared edge can be placed last on one face and first on the other, with opposite
orientations. Removing this seam then preserves every remaining face identification.
-/
open Set
namespace PoincarePairStep

/-- Choose adjacent faces and rotate their common side into opposite, end-to-start positions. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ w, Valid w → 1 < w.length →
    ∃ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
      0 < u.length ∧ 0 < v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧
      ((u++v)::rest).length < w.length ∧ Valid ((u++v)::rest) ∧
      Nonempty (P w ≃ₜ P ((u++[(e,true)])::((e,false)::v)::rest))

/-- Two marked disks sharing an oppositely oriented side can be merged in any ambient family. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  ∀ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
    0 < u.length → 0 < v.length → (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) →
    Nonempty (P ((u++[(e,true)])::((e,false)::v)::rest) ≃ₜ P ((u++v)::rest))

theorem main : H1 → H2 → PoincarePeel.H2 := by
  intro choose fuse w hw hn
  obtain ⟨u,v,e,rest,hu,hv,fresh,hlt,hvalid,⟨h⟩⟩ := choose w hw hn
  obtain ⟨g⟩ := fuse u v e rest hu hv fresh
  exact ⟨_,hlt,hvalid,⟨h.trans g⟩⟩

end PoincarePairStep

/-!
# Exposing and contracting a dual edge

Moving and orienting two faces preserves the indexed quotient. Once their common
side is in the marked position, contraction acts directly on the finite dual graph.
-/
open Set
namespace PoincareChoiceStep

/-- Bring two adjacent faces to the front, with their shared side oppositely oriented. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (r : ℝ) : D := ⟨Real.fourierChar r, (Real.fourierChar r).2.le⟩
  let P (w : List (List (ℕ × Bool))) := Quot (fun a b : Fin w.length × D =>
    ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
      (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
        z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length))
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ w, Valid w → 1 < w.length →
    ∃ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
      let a := (u++[(e,true)])::((e,false)::v)::rest
      a.length = w.length ∧ Valid a ∧ Nonempty (P w ≃ₜ P a)

/-- After the shared side is exposed, contraction preserves dual connectivity and all size bounds. -/
def H2 : Prop :=
  let Valid (w : List (List (ℕ × Bool))) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
    (∀ e, (w.flatten.filter (fun k => k.1 == e)).length ≤ 2) ∧
    ∀ i j : Fin w.length, Relation.ReflTransGen (fun i j : Fin w.length =>
      ∃ (e : ℕ) (a b : Bool), (e,a) ∈ w.get i ∧ (e,b) ∈ w.get j) i j
  ∀ (u v : List (ℕ × Bool)) (e : ℕ) (rest : List (List (ℕ × Bool))),
    Valid ((u++[(e,true)])::((e,false)::v)::rest) →
    0 < u.length ∧ 0 < v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧ Valid ((u++v)::rest)

theorem main : H1 → H2 → PoincarePairStep.H1 := by
  intro expose contract w hw hn
  obtain ⟨u,v,e,rest,hlen,hvalid,h⟩ := expose w hw hn
  obtain ⟨hu,hv,hfresh,hnew⟩ := contract u v e rest hvalid
  refine ⟨u,v,e,rest,hu,hv,hfresh,?_,hnew,h⟩
  simp only [List.length_cons] at hlen ⊢
  omega

end PoincareChoiceStep

/-! Drop the face index on a one-face polygonal gluing. -/
open Set

theorem PoincarePeel.single : PoincarePeel.H1 := by
  intro w
  letI : Subsingleton (Fin [w].length) := inferInstanceAs (Subsingleton (Fin 1))
  let D := Metric.closedBall (0:ℂ) 1
  let h : Fin [w].length × D ≃ₜ D := {
    toFun := Prod.snd
    invFun := fun x => (0,x)
    left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_snd
    continuous_invFun := continuous_const.prodMk continuous_id }
  refine ⟨Homeomorph.Quot.congr h ?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i j
  constructor
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,fun eq => hd.elim (fun f => f rfl) (fun f => f (congrArg Fin.val eq)),hn,t,hx,hy⟩
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,Or.inr (fun eq => hd (Fin.ext eq)),hn,t,hx,hy⟩

/-!
# Glue two marked polygon disks along a side
Adapted from mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32.
Copyright (c) 2026 ClassificationOfSurfaces contributors. Licensed under Apache-2.0.
-/

namespace PoincareDiskFusion
open Set
open LeanEval.Topology.ClassificationOfSurfaces
open DiskSquare
noncomputable section
abbrev D := Metric.closedBall (0 : ℂ) 1
abbrev I := Icc (0:ℝ) 1
def z (t : ℝ) : D := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def seam (l r : ℕ) (x y : D ⊕ D) :=
  ∃ t : I, x = .inl (z ((l+t)/(l+1:ℝ))) ∧ y = .inr (z ((1-t)/(r+1:ℝ)))

def disk (n : ℕ) : PolygonCell n ≃ₜ D where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := PolygonCell.continuous_val.subtype_mk _
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

theorem disk_side {n : ℕ} (i : Fin n) (t : I) :
    disk n (PolygonCell.side i t) = z ((i+t)/n) := by
  apply Subtype.ext
  change ((Circle.exp (PolygonCell.sideAngle i t)):ℂ) = (Real.fourierChar _ :ℂ)
  rw [Real.fourierChar_apply']
  congr 2
  dsimp [PolygonCell.sideAngle]
  ring

def changePair (l r : ℕ) : ChildPair l r ≃ₜ D ⊕ D :=
  (disk (l+1)).sumCongr (disk (r+1))

theorem forward {l r : ℕ} {x y : ChildPair l r} (h : ParamChildSeamGenerator l r x y) :
    seam l r (changePair l r x) (changePair l r y) := by
  cases h with
  | glue t =>
    refine ⟨t,?_,?_⟩
    · change Sum.inl (disk _ (PolygonCell.side _ _)) = _
      rw [disk_side]
      simp
    · change Sum.inr (disk _ (PolygonCell.side _ _)) = _
      rw [disk_side]
      simp

theorem backward {l r : ℕ} {x y : D ⊕ D} (h : seam l r x y) :
    ParamChildSeamGenerator l r ((changePair l r).symm x) ((changePair l r).symm y) := by
  obtain ⟨t,rfl,rfl⟩ := h
  have a : changePair l r (Sum.inl (PolygonCell.side (Fin.last l) t)) =
      Sum.inl (z ((l+t)/(l+1:ℝ))) := by
    change Sum.inl (disk _ (PolygonCell.side _ _)) = _
    rw [disk_side]
    simp
  have b : changePair l r (Sum.inr (PolygonCell.side (0:Fin (r+1)) (unitInterval.symm t))) =
      Sum.inr (z ((1-t)/(r+1:ℝ))) := by
    change Sum.inr (disk _ (PolygonCell.side _ _)) = _
    rw [disk_side]
    simp
  rw [← a,← b,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  exact .glue t

def adapt (l r : ℕ) : ParamChildGluing l r ≃ₜ Quot (seam l r) := by
  let f : ParamChildGluing l r → Quot (seam l r) := Quotient.lift (fun x => Quot.mk _ (changePair l r x)) (by
    intro x y h
    change Relation.EqvGen _ x y at h
    induction h with
    | rel _ _ h => exact Quot.sound (forward h)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  let g : Quot (seam l r) → ParamChildGluing l r := Quot.lift
    (fun x => @Quotient.mk'' (ChildPair l r) (paramChildSeamSetoid l r) ((changePair l r).symm x))
    (by intro x y h; exact Quotient.sound (Relation.EqvGen.rel _ _ (backward h)))
  exact {
    toFun := f
    invFun := g
    left_inv := by
      rintro ⟨x⟩
      change Quotient.mk _ ((changePair l r).symm (changePair l r x)) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
    right_inv := by
      rintro ⟨x⟩
      change Quot.mk _ (changePair l r ((changePair l r).symm x)) = _
      rw [Homeomorph.apply_symm_apply]
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (changePair l r).continuous)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (changePair l r).symm.continuous) }

def fusion (l r : ℕ) (hl : 0<l) (hr : 0<r) : D ≃ₜ Quot (seam l r) :=
  (disk (l+r)).symm.trans ((sourceChildGluingHomeomorph l r hl hr).trans (adapt l r))

theorem fusion_left (l r : ℕ) (hl : 0<l) (hr : 0<r) (i : Fin l) (t : I) :
    fusion l r hl hr (z ((i+t)/(l+r:ℝ))) = Quot.mk (seam l r) (.inl (z ((i+t)/(l+1:ℝ)))) := by
  have hz := disk_side (Fin.castAdd r i) t
  simp only [Fin.val_castAdd,Nat.cast_add] at hz
  rw [← hz]
  change adapt l r (sourceChildGluingHomeomorph l r hl hr ((disk _).symm ((disk _) _))) = _
  rw [Homeomorph.symm_apply_apply,sourceChildGluingHomeomorph_left_side]
  change Quot.mk _ (Sum.inl (disk _ (PolygonCell.side _ _))) = _
  rw [disk_side]
  simp

theorem fusion_right (l r : ℕ) (hl : 0<l) (hr : 0<r) (i : Fin r) (t : I) :
    fusion l r hl hr (z (((l:ℝ)+i+t)/(l+r:ℝ))) = Quot.mk (seam l r) (.inr (z (((i:ℝ)+1+t)/(r+1:ℝ)))) := by
  have hz := disk_side (Fin.natAdd l i) t
  simp only [Fin.val_natAdd,Nat.cast_add] at hz
  rw [← hz]
  change adapt l r (sourceChildGluingHomeomorph l r hl hr ((disk _).symm ((disk _) _))) = _
  rw [Homeomorph.symm_apply_apply,sourceChildGluingHomeomorph_right_side]
  change Quot.mk _ (Sum.inr (disk _ (PolygonCell.side _ _))) = _
  rw [disk_side]
  simp
end
end PoincareDiskFusion

namespace PoincareMarkedFusion
open Set PoincareDiskFusion
noncomputable section
abbrev L := ℕ × Bool
abbrev W := List L
abbrev Ws := List W
abbrev Face (w : Ws) := Fin w.length
abbrev Occ (w : Ws) := Σ f : Face w, Fin (w.get f).length
abbrev X (w : Ws) := Face w × D
def lab {w : Ws} (o : Occ w) : L := (w.get o.1).get o.2
def point {w : Ws} (o : Occ w) (t : I) : X w :=
  (o.1,z ((o.2+t)/(w.get o.1).length))
def orient (l : L) (t : I) : I := if l.2 then t else unitInterval.symm t
def edge {w : Ws} (o : Occ w) (t : I) : X w := point o (orient (lab o) t)
def Gen (w : Ws) (x y : X w) := ∃ o p : Occ w, o ≠ p ∧ (lab o).1 = (lab p).1 ∧
  ∃ t : I, x = edge o t ∧ y = edge p t

def Raw (w : Ws) (a b : X w) :=
  ∃ (i : Fin (w.get a.1).length) (j : Fin (w.get b.1).length),
    (a.1 ≠ b.1 ∨ i.val ≠ j.val) ∧ ((w.get a.1).get i).1 = ((w.get b.1).get j).1 ∧
    ∃ t : I, a.2 = z ((i+t)/(w.get a.1).length) ∧ b.2 =
      z ((j + if ((w.get a.1).get i).2 = ((w.get b.1).get j).2 then (t:ℝ) else 1-t)/(w.get b.1).length)

def key {w : Ws} (o : Occ w) : ℕ × ℕ := (o.1.val,o.2.val)
theorem key_inj {w : Ws} : Function.Injective (key (w:=w)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have h1 : i=i' := Fin.ext (congrArg Prod.fst h)
  subst i'
  have h2 : j=j' := Fin.ext (congrArg Prod.snd h)
  subst j'
  rfl

theorem orient_orient (a : L) (t : I) : orient a (orient a t) = t := by
  rcases a with ⟨a,_|_⟩ <;> simp [orient]
theorem orient_change (a b : L) (t : I) :
    ((orient b (orient a t)):ℝ) = (if a.2=b.2 then (t:ℝ) else 1-t) := by
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp [orient]
theorem raw_iff (w : Ws) (x y : X w) : Raw w x y ↔ Gen w x y := by
  constructor
  · obtain ⟨f,x⟩:=x
    obtain ⟨g,y⟩:=y
    rintro ⟨i,j,hd,hl,t,hx,hy⟩
    let o : Occ w := ⟨f,i⟩
    let p : Occ w := ⟨g,j⟩
    refine ⟨o,p,?_,hl,orient (lab o) t,?_,?_⟩
    · intro he
      rcases hd with ne|ne
      · exact ne (congrArg Sigma.fst he)
      · exact ne (congrArg (fun k : Occ w => k.2.val) he)
    · refine Prod.ext ?_ ?_
      · rfl
      simp only [edge,orient_orient]
      exact hx
    · refine Prod.ext ?_ ?_
      · rfl
      simp only [edge,point,orient_change]
      exact hy
  · rintro ⟨o,p,hd,hn,t,rfl,rfl⟩
    use o.2,p.2
    refine ⟨?_,hn,orient (lab o) t,rfl,?_⟩
    · by_contra! h
      exact hd (key_inj (Prod.ext (congrArg Fin.val h.1) h.2))
    · have hh := orient_change (lab o) (lab p) (orient (lab o) t)
      rw [orient_orient] at hh
      change z ((p.2+(orient (lab p) t:ℝ))/(w.get p.1).length) = _
      rw [hh]
      rfl

variable (u v : W) (e : ℕ) (rest : Ws)
abbrev A := (u++[(e,true)])::((e,false)::v)::rest
abbrev B := (u++v)::rest
abbrev Slots := (Fin u.length) ⊕ ((Fin v.length) ⊕ Occ rest)

def old (k : Slots u v rest) : Occ (A u v e rest) :=
  match k with
  | .inl i => ⟨0,⟨i.val,by simp [A]⟩⟩
  | .inr (.inl j) => ⟨(0:Fin (rest.length+1)).succ,j.succ⟩
  | .inr (.inr p) => ⟨p.1.succ.succ,p.2⟩
def new (k : Slots u v rest) : Occ (B u v rest) :=
  match k with
  | .inl i => ⟨0,⟨i.val,by simp [B]; omega⟩⟩
  | .inr (.inl j) => ⟨0,⟨u.length+j.val,by simp [B]⟩⟩
  | .inr (.inr p) => ⟨p.1.succ,p.2⟩
def leftSeam : Occ (A u v e rest) := ⟨0,⟨u.length,by simp [A]⟩⟩
def rightSeam : Occ (A u v e rest) := ⟨(0:Fin (rest.length+1)).succ,(0 : Fin (v.length+1))⟩
def label (k : Slots u v rest) : L :=
  match k with
  | .inl i => u.get i
  | .inr (.inl j) => v.get j
  | .inr (.inr p) => lab p

theorem old_lab (k : Slots u v rest) : lab (old u v e rest k) = label u v rest k := by
  rcases k with i|j|p
  · change (u++[(e,true)])[i.val] = u[i.val]
    exact List.getElem_append_left i.isLt
  · rfl
  · rfl
theorem new_lab (k : Slots u v rest) : lab (new u v rest k) = label u v rest k := by
  rcases k with i|j|p
  · change (u++v)[i.val] = u[i.val]
    exact List.getElem_append_left i.isLt
  · change (u++v)[u.length+j.val] = v[j.val]
    simp
  · rfl
theorem ls_lab : lab (leftSeam u v e rest) = (e,true) := by
  change (u++[(e,true)])[u.length] = _
  simp
theorem rs_lab : lab (rightSeam u v e rest) = (e,false) := rfl

def oldKey (k : Slots u v rest) : ℕ × ℕ := match k with
  | .inl i => (0,i.val) | .inr (.inl i) => (1,i.val+1)
  | .inr (.inr p) => (p.1.val+2,p.2.val)
def newKey (k : Slots u v rest) : ℕ × ℕ := match k with
  | .inl i => (0,i.val) | .inr (.inl i) => (0,u.length+i.val)
  | .inr (.inr p) => (p.1.val+1,p.2.val)
theorem key_old (k : Slots u v rest) : key (old u v e rest k) = oldKey u v rest k := by
  rcases k with i|i|p <;> rfl
theorem key_new (k : Slots u v rest) : key (new u v rest k) = newKey u v rest k := by
  rcases k with i|i|p <;> rfl

theorem old_inj : Function.Injective (old u v e rest) := by
  intro k k' he
  have hh := congrArg key he
  simp only [key_old] at hh
  rcases k with i|i|p <;> rcases k' with j|j|q <;> simp [oldKey] at hh ⊢ <;> try omega
  all_goals first | exact Fin.ext hh | exact key_inj (Prod.ext hh.1 hh.2)
theorem new_inj : Function.Injective (new u v rest) := by
  intro k k' he
  have hh := congrArg key he
  simp only [key_new] at hh
  rcases k with i|i|p <;> rcases k' with j|j|q <;> simp [newKey] at hh ⊢ <;> try omega
  all_goals first | exact Fin.ext hh | exact key_inj (Prod.ext hh.1 hh.2)

theorem new_surj : Function.Surjective (new u v rest) := by
  rintro ⟨f,i⟩
  induction f using Fin.cases with
  | zero =>
    by_cases h : i.val<u.length
    · exact ⟨.inl ⟨i.val,h⟩,key_inj rfl⟩
    · have hi : i.val < u.length+v.length := by simpa [B] using i.isLt
      refine ⟨.inr (.inl ⟨i.val-u.length,by omega⟩),key_inj ?_⟩
      refine Prod.ext ?_ ?_
      · rfl
      change u.length+(i.val-u.length)=i.val
      omega
  | succ f => exact ⟨.inr (.inr ⟨f,i⟩),rfl⟩

theorem old_cases (p : Occ (A u v e rest)) :
    p=leftSeam u v e rest ∨ p=rightSeam u v e rest ∨ ∃ k, p=old u v e rest k := by
  obtain ⟨f,i⟩ := p
  induction f using Fin.cases with
  | zero =>
    by_cases h : i.val<u.length
    · exact Or.inr (Or.inr ⟨.inl ⟨i.val,h⟩,key_inj rfl⟩)
    · have hi : i.val < u.length+1 := by simpa [A] using i.isLt
      exact Or.inl (key_inj (Prod.ext rfl (show i.val=u.length by omega)))
  | succ f =>
    induction f using Fin.cases with
    | zero =>
      induction i using Fin.cases with
      | zero => exact Or.inr (Or.inl rfl)
      | succ j => exact Or.inr (Or.inr ⟨.inr (.inl j),rfl⟩)
    | succ f => exact Or.inr (Or.inr ⟨.inr (.inr ⟨f,i⟩),rfl⟩)

theorem label_fresh (fresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) (k : Slots u v rest) :
    (label u v rest k).1 ≠ e := by
  rcases k with i|j|p
  · exact fresh _ (List.mem_append_left _ (List.mem_append_left _ (List.get_mem u i)))
  · exact fresh _ (List.mem_append_left _ (List.mem_append_right _ (List.get_mem v j)))
  · exact fresh _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨rest.get p.1,List.get_mem _ _,List.get_mem _ _⟩))

abbrev a₀ : Face (A u v e rest) := 0
abbrev a₁ : Face (A u v e rest) := (0:Fin (rest.length+1)).succ
abbrev b₀ : Face (B u v rest) := 0

def seed : D ⊕ D → Quot (Gen (A u v e rest)) :=
  Sum.elim (fun x => Quot.mk _ (a₀ u v e rest,x)) (fun x => Quot.mk _ (a₁ u v e rest,x))

theorem seed_rel {x y : D ⊕ D} (h : seam u.length v.length x y) :
    seed u v e rest x = seed u v e rest y := by
  obtain ⟨t,rfl,rfl⟩ := h
  apply Quot.sound
  refine ⟨leftSeam u v e rest,rightSeam u v e rest,?_,?_,t,?_,?_⟩
  · intro h
    have he := congrArg (fun p : Occ _ => p.1.val) h
    exact Nat.zero_ne_one he
  · rw [ls_lab,rs_lab]
  · unfold edge
    rw [ls_lab]
    refine Prod.ext ?_ ?_
    · rfl
    change z _ = z ((u.length + (t:ℝ))/(u++[(e,true)]).length)
    simp
  · unfold edge
    rw [rs_lab]
    refine Prod.ext ?_ ?_
    · rfl
    simp [point,rightSeam,orient,A]

def liftSeed : Quot (seam u.length v.length) → Quot (Gen (A u v e rest)) :=
  Quot.lift (seed u v e rest) (fun _ _ h => seed_rel u v e rest h)

theorem continuous_liftSeed : Continuous (liftSeed u v e rest) := by
  apply continuous_quot_lift
  exact Continuous.sumElim (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))
    (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))

variable (hu : 0<u.length) (hv : 0<v.length)

def down (x : X (A u v e rest)) : X (B u v rest) :=
  let h := fusion u.length v.length hu hv
  Fin.cases (fun t : D => (b₀ u v rest,h.symm (Quot.mk _ (Sum.inl t))))
    (Fin.cases (fun t : D => (b₀ u v rest,h.symm (Quot.mk _ (Sum.inr t))))
      (fun k t => (k.succ,t))) x.1 x.2

def up (x : X (B u v rest)) : Quot (Gen (A u v e rest)) :=
  Fin.cases (fun t : D => liftSeed u v e rest (fusion u.length v.length hu hv t))
    (fun k t => Quot.mk _ (k.succ.succ,t)) x.1 x.2

theorem continuous_down : Continuous (down u v e rest hu hv) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  induction i using Fin.cases with
  | zero =>
    exact continuous_const.prodMk ((fusion _ _ hu hv).symm.continuous.comp (continuous_quot_mk.comp continuous_inl))
  | succ i =>
    induction i using Fin.cases with
    | zero => exact continuous_const.prodMk ((fusion _ _ hu hv).symm.continuous.comp (continuous_quot_mk.comp continuous_inr))
    | succ i => exact continuous_const.prodMk continuous_id

theorem continuous_up : Continuous (up u v e rest hu hv) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  induction i using Fin.cases with
  | zero => exact (continuous_liftSeed u v e rest).comp (fusion _ _ hu hv).continuous
  | succ i => exact continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem down_point (k : Slots u v rest) (t : I) :
    down u v e rest hu hv (point (old u v e rest k) t) = point (new u v rest k) t := by
  rcases k with i|j|p
  · refine Prod.ext ?_ ?_
    · rfl
    have h := congrArg (fusion _ _ hu hv).symm (fusion_left _ _ hu hv i t)
    rw [Homeomorph.symm_apply_apply] at h
    change (fusion _ _ hu hv).symm (Quot.mk _ (Sum.inl (z _))) = z _
    simpa [point,A,B,old,new] using h.symm
  · refine Prod.ext ?_ ?_
    · rfl
    have h := congrArg (fusion _ _ hu hv).symm (fusion_right _ _ hu hv j t)
    rw [Homeomorph.symm_apply_apply] at h
    change (fusion _ _ hu hv).symm (Quot.mk _ (Sum.inr (z _))) = z _
    simpa [point,A,B,old,new] using h.symm
  · rfl

theorem up_point (k : Slots u v rest) (t : I) :
    up u v e rest hu hv (point (new u v rest k) t) = Quot.mk _ (point (old u v e rest k) t) := by
  rcases k with i|j|p
  · change liftSeed u v e rest (fusion _ _ hu hv (z _)) = _
    have h := congrArg (liftSeed u v e rest) (fusion_left _ _ hu hv i t)
    simpa [point,A,B,old,new,liftSeed,seed] using h
  · change liftSeed u v e rest (fusion _ _ hu hv (z _)) = _
    have h := congrArg (liftSeed u v e rest) (fusion_right _ _ hu hv j t)
    simpa [point,A,B,old,new,liftSeed,seed] using h
  · rfl

theorem down_edge (k : Slots u v rest) (t : I) :
    down u v e rest hu hv (edge (old u v e rest k) t) = edge (new u v rest k) t := by
  simp only [edge,old_lab,new_lab,down_point]
theorem up_edge (k : Slots u v rest) (t : I) :
    up u v e rest hu hv (edge (new u v rest k) t) = Quot.mk _ (edge (old u v e rest k) t) := by
  simp only [edge,old_lab,new_lab,up_point]


theorem down_seam (t : I) :
    down u v e rest hu hv (edge (leftSeam u v e rest) t) =
    down u v e rest hu hv (edge (rightSeam u v e rest) t) := by
  unfold edge
  rw [ls_lab,rs_lab]
  refine Prod.ext ?_ ?_
  · rfl
  · apply congrArg (fusion _ _ hu hv).symm
    apply Quot.sound
    refine ⟨t,?_,?_⟩
    · simp [point,leftSeam,orient,A]
    · simp [point,rightSeam,orient,A]

variable (fresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e)

include fresh in
theorem down_rel {x y : X (A u v e rest)} (rel : Gen (A u v e rest) x y) :
    Quot.mk (Gen (B u v rest)) (down u v e rest hu hv x) =
    Quot.mk _ (down u v e rest hu hv y) := by
  obtain ⟨o,p,hd,hl,t,rfl,rfl⟩ := rel
  rcases old_cases u v e rest o with rfl|rfl|⟨i,rfl⟩ <;>
    rcases old_cases u v e rest p with rfl|rfl|⟨j,rfl⟩
  · exact (hd rfl).elim
  · rw [down_seam]
  · exact (label_fresh u v e rest fresh j (by simpa only [ls_lab,old_lab] using hl.symm)).elim
  · rw [down_seam]
  · exact (hd rfl).elim
  · exact (label_fresh u v e rest fresh j (by simpa only [rs_lab,old_lab] using hl.symm)).elim
  · exact (label_fresh u v e rest fresh i (by simpa only [ls_lab,old_lab] using hl)).elim
  · exact (label_fresh u v e rest fresh i (by simpa only [rs_lab,old_lab] using hl)).elim
  · rw [down_edge,down_edge]
    apply Quot.sound
    refine ⟨new u v rest i,new u v rest j,fun he => hd (congrArg (old u v e rest) (new_inj u v rest he)),?_,t,rfl,rfl⟩
    simpa only [new_lab,old_lab] using hl

theorem up_rel {x y : X (B u v rest)} (h : Gen (B u v rest) x y) :
    up u v e rest hu hv x = up u v e rest hu hv y := by
  obtain ⟨i,j,hd,hl,t,rfl,rfl⟩ := h
  obtain ⟨i,rfl⟩ := new_surj u v rest i
  obtain ⟨j,rfl⟩ := new_surj u v rest j
  rw [up_edge,up_edge]
  exact Quot.sound ⟨old u v e rest i,old u v e rest j,
    fun he => hd (congrArg (new u v rest) (old_inj u v e rest he)),by simpa only [new_lab,old_lab] using hl,t,rfl,rfl⟩

def project : Quot (Gen (A u v e rest)) → Quot (Gen (B u v rest)) :=
  Quot.lift (fun x => Quot.mk _ (down u v e rest hu hv x)) (fun _ _ h => down_rel u v e rest hu hv fresh h)
def includeCell : Quot (Gen (B u v rest)) → Quot (Gen (A u v e rest)) :=
  Quot.lift (up u v e rest hu hv) (fun _ _ h => up_rel u v e rest hu hv h)

theorem project_seed (q : Quot (seam u.length v.length)) :
    project u v e rest hu hv fresh (liftSeed u v e rest q) =
      Quot.mk _ (b₀ u v rest,(fusion _ _ hu hv).symm q) := by
  obtain ⟨x|y⟩ := q <;> rfl

def merge : Quot (Gen (A u v e rest)) ≃ₜ Quot (Gen (B u v rest)) where
  toFun := project u v e rest hu hv fresh
  invFun := includeCell u v e rest hu hv
  left_inv := by
    rintro ⟨⟨i,x⟩⟩
    induction i using Fin.cases with
    | zero =>
      change liftSeed u v e rest (fusion _ _ hu hv ((fusion _ _ hu hv).symm (Quot.mk _ (Sum.inl x)))) = _
      rw [Homeomorph.apply_symm_apply]
      rfl
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        change liftSeed u v e rest (fusion _ _ hu hv ((fusion _ _ hu hv).symm (Quot.mk _ (Sum.inr x)))) = _
        rw [Homeomorph.apply_symm_apply]
        rfl
      | succ i => rfl
  right_inv := by
    rintro ⟨⟨i,x⟩⟩
    induction i using Fin.cases with
    | zero =>
      change project u v e rest hu hv fresh (liftSeed u v e rest (fusion _ _ hu hv x)) = _
      rw [project_seed,Homeomorph.symm_apply_apply]
    | succ i => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_down u v e rest hu hv))
  continuous_invFun := continuous_quot_lift _ (continuous_up u v e rest hu hv)

include hu hv fresh in
theorem fuse_marked : Nonempty (Quot (Raw (A u v e rest)) ≃ₜ Quot (Raw (B u v rest))) :=
  ⟨(Homeomorph.Quot.congrRight (raw_iff _)).trans ((merge u v e rest hu hv fresh).trans
    (Homeomorph.Quot.congrRight (fun x y => (raw_iff _ x y).symm)))⟩

end
end PoincareMarkedFusion

/-!
# Rotating a signed polygon through one boundary side

Rotation of the disk by a full turn divided by the boundary length shifts each
parametrized edge to its successor, including the last edge across angle zero.
The unchanged signed labels then induce a homeomorphism on the glued polygons.
-/
namespace PoincareWordRotation
open Set
noncomputable section
abbrev D := Metric.closedBall (0 : ℂ) 1
abbrev Word := List (ℕ × Bool)
def z (t : ℝ) : D := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def R (w : Word) (x y : D) :=
  ∃ i j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
  ∃ t : Icc (0 : ℝ) 1, x = z ((i+t)/w.length) ∧
    y = z ((j+if (w.get i).2 = (w.get j).2 then (t:ℝ) else 1-t)/w.length)

def rotate (c : Circle) : D ≃ₜ D where
  toFun x := ⟨(c:ℂ)*x.val, by simpa only [Metric.mem_closedBall,dist_zero_right,norm_mul,Circle.norm_coe,one_mul] using x.2⟩
  invFun x := ⟨((c⁻¹:Circle):ℂ)*x.val, by simpa only [Metric.mem_closedBall,dist_zero_right,norm_mul,Circle.norm_coe,one_mul] using x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := (by fun_prop : Continuous (fun x : D => (c:ℂ)*x.val)).subtype_mk _
  continuous_invFun := (by fun_prop : Continuous (fun x : D => ((c⁻¹:Circle):ℂ)*x.val)).subtype_mk _

theorem rotate_z (a t : ℝ) : rotate (Real.fourierChar a) (z t) = z (a+t) := by
  apply Subtype.ext
  simp [rotate,z,AddChar.map_add_eq_mul]

theorem z_add_one (t : ℝ) : z (t+1) = z t := by
  apply Subtype.ext
  simp [z,AddChar.map_add_eq_mul,Real.fourierChar_apply',Circle.exp_two_pi]

def ix (w : Word) (a : ℕ × Bool) : Fin (w++[a]).length ≃ Fin (a::w).length :=
  (finCongr (by simp)).trans (finRotate (w.length+1))

theorem ix_get (w : Word) (a : ℕ × Bool) (i : Fin (w++[a]).length) :
    (a::w).get (ix w a i) = (w++[a]).get i := by
  let j : Fin (w.length+1) := ⟨i.val,by simpa using i.isLt⟩
  change (a::w)[(finRotate _ j).val] = (w++[a])[i.val]
  by_cases hi : i.val < w.length
  · simp only [show (finRotate _ j).val = i.val+1 from congrArg Fin.val (finRotate_of_lt hi),List.getElem_cons_succ,List.getElem_append_left hi]
  · have eq : i.val = w.length := by have := j.isLt; dsimp [j] at this; omega
    have jl : j = Fin.last w.length := Fin.ext eq
    simp [jl,eq]

theorem ix_z (w : Word) (a : ℕ × Bool) (i : Fin (w++[a]).length) (t : ℝ) :
    rotate (Real.fourierChar (1/(w.length+1:ℝ))) (z ((i+t)/(w++[a]).length)) =
      z (((ix w a i:ℕ)+t)/(a::w).length) := by
  let j : Fin (w.length+1) := ⟨i.val,by simpa using i.isLt⟩
  rw [rotate_z]
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,zero_add]
  change z (1 / ((w.length:ℝ)+1) + (i.val+t)/((w.length:ℝ)+1)) =
    z (((finRotate _ j).val+t)/((w.length:ℝ)+1))
  by_cases hi : i.val < w.length
  · rw [show (finRotate _ j).val = i.val+1 from congrArg Fin.val (finRotate_of_lt hi)]
    push_cast
    congr 1
    ring
  · have eq : i.val = w.length := by have := j.isLt; dsimp [j] at this; omega
    have jl : j = Fin.last w.length := Fin.ext eq
    simp only [jl,finRotate_last,Fin.val_zero,Nat.cast_zero,zero_add,eq]
    rw [← z_add_one (t/((w.length:ℝ)+1))]
    congr 1
    field_simp
    ring

theorem rotate_word (a : ℕ × Bool) (w : Word) :
    Nonempty (Quot (R (a::w)) ≃ₜ Quot (R (w++[a]))) := by
  let h := rotate (Real.fourierChar (1/(w.length+1:ℝ)))
  let e := ix w a
  refine ⟨(Homeomorph.Quot.congr h (rX := R (w++[a])) (rY := R (a::w)) ?_).symm⟩
  intro x y
  constructor
  · rintro ⟨i,j,hd,hn,t,rfl,rfl⟩
    refine ⟨e i,e j,e.injective.ne hd,?_,t,ix_z w a i t,?_⟩
    · simpa only [e,ix_get] using hn
    · simpa only [e,ix_get] using ix_z w a j (if ((w++[a]).get i).2 = ((w++[a]).get j).2 then (t:ℝ) else 1-t)
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [e,ix_get] at hn hy
    exact ⟨i,j,fun eq => hd (congrArg e eq),hn,t,h.injective (hx.trans (ix_z w a i t).symm),
      h.injective (hy.trans (ix_z w a j _).symm)⟩
end
end PoincareWordRotation

namespace PoincareFaceMoves
open Set PoincareDiskFusion PoincareMarkedFusion
noncomputable section

def mark (u : W) (i : Fin u.length) (t : I) := z ((i+(orient (u.get i) t:ℝ))/u.length)
structure CellIso (u v : W) where
  idx : Fin u.length ≃ Fin v.length
  homeo : D ≃ₜ D
  name : ∀ i, (u.get i).1 = (v.get (idx i)).1
  marked : ∀ i t, homeo (mark u i t) = mark v (idx i) t
  names : (u.map Prod.fst).Perm (v.map Prod.fst)

namespace CellIso
def ident (u : W) : CellIso u u := ⟨.refl _,.refl _,fun _ => rfl,fun _ _ => rfl,.refl _⟩
def seq {u v w : W} (x : CellIso u v) (y : CellIso v w) : CellIso u w :=
  ⟨x.idx.trans y.idx,x.homeo.trans y.homeo,fun i => (x.name i).trans (y.name _),
   fun i t => (congrArg y.homeo (x.marked i t)).trans (y.marked _ t),x.names.trans y.names⟩
def inverse {u v : W} (x : CellIso u v) : CellIso v u where
  idx := x.idx.symm
  homeo := x.homeo.symm
  name j := by simpa only [Equiv.apply_symm_apply] using (x.name (x.idx.symm j)).symm
  marked i t := by
    apply x.homeo.injective
    rw [Homeomorph.apply_symm_apply,x.marked,Equiv.apply_symm_apply]
  names := x.names.symm

def rotate (a : L) (u : W) : CellIso (u++[a]) (a::u) where
  idx := PoincareWordRotation.ix u a
  homeo := PoincareWordRotation.rotate (Real.fourierChar (1/(u.length+1:ℝ)))
  name i := congrArg Prod.fst (PoincareWordRotation.ix_get u a i).symm
  marked i t := by
    unfold mark
    rw [PoincareWordRotation.ix_get]
    exact PoincareWordRotation.ix_z u a i _
  names := by simpa using (List.perm_append_comm (l₁:=u.map Prod.fst) (l₂:=[a.1]))

def cycle (u v : W) : CellIso (u++v) (v++u) := by
  induction u generalizing v with
  | nil => simpa using ident v
  | cons a u ih =>
    have h := (rotate a (u++v)).inverse
    rw [List.append_assoc] at h
    have g := ih (v++[a])
    rw [List.append_assoc,List.singleton_append] at g
    exact h.seq g

def flip (u : W) := u.reverse.map (fun k => (k.1,!k.2))
def reflDisk : D ≃ₜ D where
  toFun x := ⟨star x.val,by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2⟩
  invFun x := ⟨star x.val,by simpa only [Metric.mem_closedBall,dist_zero_right,norm_star] using x.2⟩
  left_inv x := Subtype.ext (star_star _)
  right_inv x := Subtype.ext (star_star _)
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_star.comp continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; exact continuous_star.comp continuous_subtype_val
theorem refl_z (t : ℝ) : reflDisk (z t) = z (1-t) := by
  have h : z (1-t) = z (-t) := by
    rw [show 1-t = -t+1 by ring]
    exact PoincareWordRotation.z_add_one _
  rw [h]
  apply Subtype.ext
  change star (Real.fourierChar t : ℂ) = (Real.fourierChar (-t) : ℂ)
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  rfl
def ixFlip (u : W) : Fin u.length ≃ Fin (flip u).length := Fin.revPerm.trans (finCongr (by simp [flip]))
theorem flip_get (u : W) (i : Fin u.length) : (flip u).get (ixFlip u i) = ((u.get i).1,!(u.get i).2) := by
  have hi : (ixFlip u i).val = u.length-(i.val+1) := rfl
  simp only [flip,List.get_eq_getElem,List.getElem_map,List.getElem_reverse]
  apply congrArg (fun k : L => (k.1,!k.2))
  apply getElem_congr_idx
  omega

def reflect (u : W) : CellIso u (flip u) where
  idx := ixFlip u
  homeo := reflDisk
  name i := by rw [flip_get]
  marked i t := by
    dsimp only [mark]
    rw [refl_z,flip_get]
    have hi : ((ixFlip u i).val:ℝ) = u.length-1-i.val := by
      change ((u.length-(i.val+1):ℕ):ℝ) = _
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hp : (u.length:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    rw [hi,show (flip u).length=u.length by simp [flip]]
    rcases hk : u.get i with ⟨k,b⟩
    cases b <;> dsimp [orient,unitInterval.symm] <;> congr 1 <;> field_simp <;> ring
  names := by
    have h : (flip u).map Prod.fst = (u.map Prod.fst).reverse := by simp [flip,List.map_map,List.map_reverse,Function.comp_def]
    rw [h]
    exact (List.reverse_perm _).symm
end CellIso
end
end PoincareFaceMoves

namespace PoincareFaceMoves
open Set PoincareDiskFusion PoincareMarkedFusion
noncomputable section
structure FamilyIso (w w' : Ws) where
  idx : Face w ≃ Face w'
  cell : ∀ i, CellIso (w.get i) (w'.get (idx i))
  names : (w.flatten.map Prod.fst).Perm (w'.flatten.map Prod.fst)

namespace FamilyIso
def ident (w : Ws) : FamilyIso w w := ⟨.refl _,fun i => .ident (w.get i),.refl _⟩
def seq {x y z : Ws} (e : FamilyIso x y) (f : FamilyIso y z) : FamilyIso x z :=
  ⟨e.idx.trans f.idx,fun i => (e.cell i).seq (f.cell _),e.names.trans f.names⟩

def extend {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n+1) ≃ Fin (m+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

def cons {u v : W} {w w' : Ws} (a : CellIso u v) (f : FamilyIso w w') : FamilyIso (u::w) (v::w') where
  idx := extend f.idx
  cell := by
    intro i
    induction i using Fin.cases with
    | zero => exact a
    | succ i => exact f.cell i
  names := by simpa using a.names.append f.names

def swapIx (n : ℕ) : Fin (n+2) ≃ Fin (n+2) :=
  Equiv.swap 0 (0:Fin (n+1)).succ
def swap (u v : W) (w : Ws) : FamilyIso (u::v::w) (v::u::w) where
  idx := swapIx _
  cell := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [show swapIx w.length 0 = (0:Fin (w.length+1)).succ from Equiv.swap_apply_left ..]
      exact CellIso.ident _
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        rw [show swapIx w.length (0:Fin (w.length+1)).succ = 0 from Equiv.swap_apply_right ..]
        exact CellIso.ident _
      | succ i =>
        rw [show swapIx w.length i.succ.succ = i.succ.succ from Equiv.swap_apply_of_ne_of_ne (by simp) (fun hh => Fin.succ_ne_zero i (Fin.succ_injective _ hh))]
        exact CellIso.ident _
  names := by simpa [List.append_assoc] using (List.perm_append_comm (l₁:=u.map Prod.fst) (l₂:=v.map Prod.fst)).append_right (w.flatten.map Prod.fst)

theorem ofPerm {u v : Ws} (p : u.Perm v) : Nonempty (FamilyIso u v) := by
  induction p with
  | nil => exact ⟨ident _⟩
  | cons a _ h => exact h.map (cons (.ident a))
  | swap a b _ => exact ⟨swap b a _⟩
  | trans _ _ ha hb => exact ⟨ha.some.seq hb.some⟩

variable {w w' : Ws} (E : FamilyIso w w')
def occ : Occ w ≃ Occ w' := Equiv.sigmaCongr E.idx (fun i => (E.cell i).idx)
def pre : X w ≃ₜ X w' where
  toFun x := (E.idx x.1,(E.cell x.1).homeo x.2)
  invFun y := (E.idx.symm y.1,(E.cell (E.idx.symm y.1)).homeo.symm y.2)
  left_inv x := by
    obtain ⟨f,x⟩ := x
    change (E.idx.symm (E.idx f),(E.cell (E.idx.symm (E.idx f))).homeo.symm ((E.cell f).homeo x)) = _
    rw [Equiv.symm_apply_apply,Homeomorph.symm_apply_apply]
  right_inv y := by simp
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun d : D => (E.idx i,(E.cell i).homeo d))
    exact (continuous_const (y:=E.idx i)).prodMk (E.cell i).homeo.continuous
  continuous_invFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun d : D => (E.idx.symm i,(E.cell (E.idx.symm i)).homeo.symm d))
    exact (continuous_const (y:=E.idx.symm i)).prodMk (E.cell (E.idx.symm i)).homeo.symm.continuous

theorem pre_edge (o : Occ w) (t : I) : E.pre (edge o t) = edge (E.occ o) t := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact (E.cell o.1).marked o.2 t
theorem occ_name (o : Occ w) : (lab o).1 = (lab (E.occ o)).1 := (E.cell o.1).name o.2

def space : Quot (Raw w) ≃ₜ Quot (Raw w') :=
  ((Homeomorph.Quot.congrRight (raw_iff w)).trans (Homeomorph.Quot.congr E.pre (rX:=Gen w) (rY:=Gen w') (by
    intro x y
    constructor
    · rintro ⟨o,p,hd,hl,t,rfl,rfl⟩
      exact ⟨E.occ o,E.occ p,E.occ.injective.ne hd,(E.occ_name o).symm.trans (hl.trans (E.occ_name p)),t,E.pre_edge o t,E.pre_edge p t⟩
    · rintro ⟨o,p,hd,hl,t,hx,hy⟩
      obtain ⟨i,rfl⟩ := E.occ.surjective o
      obtain ⟨j,rfl⟩ := E.occ.surjective p
      exact ⟨i,j,fun h => hd (congrArg E.occ h),(E.occ_name i).trans (hl.trans (E.occ_name j).symm),t,
        E.pre.injective (hx.trans (E.pre_edge i t).symm),E.pre.injective (hy.trans (E.pre_edge j t).symm)⟩))).trans
    (Homeomorph.Quot.congrRight (fun x y => (raw_iff w' x y).symm))

def Adj (w : Ws) (f g : Face w) := ∃ e a b, (e,a)∈w.get f ∧ (e,b)∈w.get g
def Valid (w : Ws) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
  (∀ e, (w.flatten.filter (fun k => k.1==e)).length ≤ 2) ∧ ∀ i j, Relation.ReflTransGen (Adj w) i j
include E in
theorem lengths : w.length = w'.length := by simpa only [Fintype.card_fin] using Fintype.card_congr E.idx
include E in
theorem valid (h : Valid w) : Valid w' := by
  obtain ⟨hne,hsize,hcap,hd⟩ := h
  have ha (f : Face w) {n : ℕ} {b : Bool} (hm : (n,b)∈w.get f) :
      ∃ c, (n,c)∈w'.get (E.idx f) := by
    obtain ⟨i,hi⟩ := List.get_of_mem hm
    have h := (E.cell f).name i
    rw [hi] at h
    let k := (w'.get (E.idx f)).get ((E.cell f).idx i)
    exact ⟨k.2,by rw [show n=k.1 from h]; exact List.get_mem _ _⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have := E.lengths
    simp [h] at this
    exact hne this
  · intro v hv
    obtain ⟨j,rfl⟩ := List.get_of_mem hv
    obtain ⟨i,rfl⟩ := E.idx.surjective j
    have he := Fintype.card_congr (E.cell i).idx
    simp only [Fintype.card_fin] at he
    exact he ▸ hsize _ (List.get_mem _ i)
  · intro e
    have he := E.names.countP_eq (fun k => k==e)
    simp only [List.countP_map] at he
    simp only [List.countP_eq_length_filter,Function.comp_def] at he
    exact he ▸ hcap e
  · intro i j
    obtain ⟨i,rfl⟩ := E.idx.surjective i
    obtain ⟨j,rfl⟩ := E.idx.surjective j
    apply (hd i j).lift E.idx
    rintro f g ⟨n,a,b,hf,hg⟩
    obtain ⟨a,hfa⟩ := ha f hf
    obtain ⟨b,hb⟩ := ha g hg
    exact ⟨n,a,b,hfa,hb⟩
end FamilyIso
end
end PoincareFaceMoves

namespace PoincareFaceMoves
open Set PoincareDiskFusion PoincareMarkedFusion
noncomputable section
open FamilyIso

theorem displaySign (w : W) (e : ℕ) (b sign : Bool) (hm : (e,b)∈w) :
    ∃ v : W, Nonempty (CellIso w v) ∧ (e,sign)∈v := by
  by_cases eq : b=sign
  · exact ⟨w,⟨.ident w⟩,eq ▸ hm⟩
  · refine ⟨CellIso.flip w,⟨.reflect w⟩,List.mem_map.mpr ?_⟩
    refine ⟨(e,b),by simpa using hm,?_⟩
    cases b <;> cases sign <;> simp_all

theorem displayLast (w : W) (e : ℕ) (b : Bool) (h : (e,b)∈w) :
    ∃ u : W, Nonempty (CellIso w (u++[(e,true)])) := by
  obtain ⟨v,⟨iso⟩,hv⟩ := displaySign w e b true h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hv
  have rot := CellIso.cycle (l++[(e,true)]) r
  rw [List.append_assoc,List.singleton_append] at rot
  exact ⟨r++l,⟨by simpa only [List.append_assoc] using iso.seq rot⟩⟩
theorem displayFirst (w : W) (e : ℕ) (b : Bool) (h : (e,b)∈w) :
    ∃ u : W, Nonempty (CellIso w ((e,false)::u)) := by
  obtain ⟨v,⟨iso⟩,hv⟩ := displaySign w e b false h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hv
  exact ⟨r++l,⟨iso.seq (CellIso.cycle l ((e,false)::r))⟩⟩

theorem chooseEdge (w : Ws) (hc : ∀ i j, Relation.ReflTransGen (Adj w) i j) (hn : 1<w.length) :
    ∃ i j : Face w, i≠j ∧ Adj w i j := by
  by_contra! h
  have eq (i j : Face w) : i=j := by
    have hg := hc i j
    induction hg with
    | refl => rfl
    | tail hp step ih =>
      exact ih.trans (by by_contra no; exact h _ _ no step)
  have neq := eq ⟨0,by omega⟩ ⟨1,hn⟩
  exact Nat.zero_ne_one (congrArg Fin.val neq)

theorem bringPair (w : Ws) (i j : Face w) (hd : i≠j) :
    ∃ rest, w.Perm ((w.get i)::(w.get j)::rest) := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons u w ih =>
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hd rfl).elim
      | succ j =>
        exact ⟨w.eraseIdx j.val, (List.getElem_cons_eraseIdx_perm j.isLt).symm.cons u⟩
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exact ⟨w.eraseIdx i.val,((List.getElem_cons_eraseIdx_perm i.isLt).symm.cons u).trans (.swap _ _ _)⟩
      | succ j =>
        obtain ⟨r,hr⟩ := ih i j (fun he => hd (congrArg Fin.succ he))
        let x := w.get i
        let y := w.get j
        exact ⟨u::r,(hr.cons u).trans ((List.Perm.swap x u (y::r)).trans ((List.Perm.swap y u r).cons x))⟩

theorem exposed (w : Ws) (hw : Valid w) (hn : 1<w.length) :
    ∃ (u v : W) (e : ℕ) (rest : Ws),
      let a := (u++[(e,true)])::((e,false)::v)::rest
      a.length=w.length ∧ Valid a ∧ Nonempty (Quot (Raw w) ≃ₜ Quot (Raw a)) := by
  obtain ⟨i,j,hd,e,s,t,hs,ht⟩ := chooseEdge w hw.2.2.2 hn
  obtain ⟨rest,perm⟩ := bringPair w i j hd
  obtain ⟨p⟩ := FamilyIso.ofPerm perm
  obtain ⟨u,⟨hu⟩⟩ := displayLast _ e s hs
  obtain ⟨v,⟨hv⟩⟩ := displayFirst _ e t ht
  let f := p.seq (FamilyIso.cons hu (FamilyIso.cons hv (FamilyIso.ident rest)))
  exact ⟨u,v,e,rest,f.lengths.symm,f.valid hw,⟨f.space⟩⟩
end
end PoincareFaceMoves

namespace PoincareDualContraction
abbrev L := ℕ × Bool
abbrev W := List L
abbrev Ws := List W
abbrev F (w : Ws) := Fin w.length
def Adj (w : Ws) (f g : F w) := ∃ (e : ℕ) (a b : Bool), (e,a)∈w.get f ∧ (e,b)∈w.get g
def count (w : W) (e : ℕ) := (w.filter (fun k => k.1==e)).length
def Valid (w : Ws) := w ≠ [] ∧ (∀ u ∈ w, 3 ≤ u.length) ∧
  (∀ e, count w.flatten e ≤ 2) ∧ ∀ i j, Relation.ReflTransGen (Adj w) i j

variable (u v : W) (e : ℕ) (rest : Ws)
abbrev A := (u++[(e,true)])::((e,false)::v)::rest
abbrev B := (u++v)::rest
theorem counts (p : ℕ) :
    count (A u v e rest).flatten p = count (B u v rest).flatten p + (if e=p then 2 else 0) := by
  by_cases h:e=p <;> simp [A,B,count,List.filter_cons,h] <;> omega

def cur (f : F (A u v e rest)) : F (B u v rest) :=
  Fin.cases 0 (Fin.cases 0 Fin.succ) f
theorem cur_surj : Function.Surjective (cur u v e rest) := by
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨0,rfl⟩
  | succ i => exact ⟨i.succ.succ,rfl⟩

theorem keep {f : F (A u v e rest)} {k : L} (h : k∈(A u v e rest).get f) (hke : k.1≠e) :
    k∈(B u v rest).get (cur u v e rest f) := by
  induction f using Fin.cases with
  | zero =>
    change k ∈ u++[(e,true)] at h
    change k ∈ u++v
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append_left _ h
    · obtain rfl := List.mem_singleton.mp h
      exact (hke rfl).elim
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      change k∈(e,false)::v at h
      rcases List.mem_cons.mp h with rfl|h
      · exact (hke rfl).elim
      · exact List.mem_append_right _ h
    | succ i => exact h

theorem contracted (fresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1≠e)
    {f : F (A u v e rest)} {b : Bool} (h : (e,b)∈(A u v e rest).get f) : cur u v e rest f = 0 := by
  induction f using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hr : (e,b) ∈ rest.flatten := List.mem_flatten.mpr ⟨rest.get i,List.get_mem _ _,h⟩
      exact (fresh _ (List.mem_append_right _ hr) rfl).elim

theorem contract (val : Valid (A u v e rest)) :
    0<u.length ∧ 0<v.length ∧ (∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e) ∧ Valid (B u v rest) := by
  obtain ⟨_,size,cap,conn⟩ := val
  have hs := size (u++[(e,true)]) (by simp [A])
  have ht := size ((e,false)::v) (by simp [A])
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hs ht
  have hfresh : ∀ k ∈ u ++ v ++ rest.flatten, k.1 ≠ e := by
    intro k hk he
    have hg : k∈(B u v rest).flatten := by simpa only [B,List.flatten_cons] using hk
    have hmem : k ∈ (B u v rest).flatten.filter (fun k => k.1==e) :=
      List.mem_filter.mpr ⟨hg,beq_iff_eq.mpr he⟩
    have hp := List.length_pos_of_mem hmem
    change 0<count (B u v rest).flatten e at hp
    have ht := cap e
    rw [counts,if_pos rfl] at ht
    omega
  refine ⟨by omega,by omega,hfresh,List.cons_ne_nil _ _,?_,?_,?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hr
    · simp
      omega
    · exact size _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · intro p
    have h := cap p
    rw [counts] at h
    omega
  · have adj {f g : F (A u v e rest)} (edge : Adj _ f g) :
        Relation.ReflTransGen (Adj (B u v rest)) (cur u v e rest f) (cur u v e rest g) := by
      obtain ⟨p,a,b,ha,hb⟩ := edge
      by_cases hp : p=e
      · subst p
        rw [contracted u v e rest hfresh ha,contracted u v e rest hfresh hb]
      · exact .single ⟨p,a,b,keep u v e rest ha hp,keep u v e rest hb hp⟩
    intro i j
    obtain ⟨i,rfl⟩ := cur_surj u v e rest i
    obtain ⟨j,rfl⟩ := cur_surj u v e rest j
    have h := conn i j
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (adj h)

end PoincareDualContraction

theorem PoincareWholeFamily.merge : PoincareWholeFamily.Goal :=
  PoincarePeel.main PoincarePeel.single
    (PoincarePairStep.main (PoincareChoiceStep.main PoincareFaceMoves.exposed PoincareDualContraction.contract)
      PoincareMarkedFusion.fuse_marked)

open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
open SurfaceCellComplex (SignedDart)

namespace SurfaceWordAlphabet

private theorem internal_of_distinct {P : FiniteCyclicPresentation}
    (a b : P.BoundaryOccurrence) (hne : a ≠ b) (he : b.edge = a.edge) :
    ¬ P.IsBoundaryEdge a.edge := by
  have ha := (P.mem_edgeOccurrences a.edge a).mpr rfl
  have hb := (P.mem_edgeOccurrences a.edge b).mpr he
  have h := Finset.one_lt_card.mpr ⟨a,ha,b,hb,hne⟩
  intro hbound
  change P.edgeMultiplicity a.edge = 1 at hbound
  rw [P.edgeMultiplicity_eq_card_edgeOccurrences] at hbound
  omega

def sidePairs (P : FiniteCyclicPresentation) (x y : P.PolygonalPreRealization) : Prop :=
  ∃ a b : P.BoundaryOccurrence, a ≠ b ∧ b.edge = a.edge ∧ ∃ t : unitInterval,
    x = (P.occurrenceSide a).point t ∧
    y = (P.occurrenceSide b).point (if b.dart = a.dart then t else unitInterval.symm t)

/-- For a valid finite cyclic presentation, the desk's sign comparison is exactly
the parameter direction of each elementary boundary identification. -/
theorem generator_iff (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid)
    (x y : P.PolygonalPreRealization) :
    PolygonGluing.Generator (P.polygonalIdentifications valid) x y ↔ sidePairs P x y := by
  constructor
  · rintro ⟨id,⟨pair,rfl⟩,t⟩
    rcases pair with ⟨a,b,hne,ha,hb,dir,hdir⟩
    cases dir with
    | same =>
      change b.dart = a.dart at hdir
      refine ⟨a,b,hne,congrArg edgeOfDart hdir,t,rfl,?_⟩
      rw [if_pos hdir]; rfl
    | opposite =>
      change b.dart = a.dart.flip at hdir
      have hf (d : P.Dart) : d.flip ≠ d := by cases d <;> simp [SignedDart.flip]
      have he : b.edge = a.edge := by
        change edgeOfDart b.dart = edgeOfDart a.dart
        rw [hdir]; cases a.dart <;> rfl
      refine ⟨a,b,hne,he,t,rfl,?_⟩
      rw [if_neg (show b.dart ≠ a.dart from hdir ▸ hf _)]; rfl
  · rintro ⟨a,b,hne,he,t,rfl,rfl⟩
    have ha := internal_of_distinct a b hne he
    have hb : ¬ P.IsBoundaryEdge b.edge := he ▸ ha
    by_cases same : b.dart = a.dart
    · rw [if_pos same]
      let pair : P.BoundaryPairing := ⟨a,b,hne,ha,hb,.same,same⟩
      exact PolygonGluing.Generator.glue pair.identification (pairing_identification_mem valid pair) t
    · rw [if_neg same]
      have comp : b.dart = a.dart.flip := by
        change edgeOfDart b.dart = edgeOfDart a.dart at he
        cases ha' : a.dart <;> cases hb' : b.dart <;> simp_all [edgeOfDart,SignedDart.flip]
      let pair : P.BoundaryPairing := ⟨a,b,hne,ha,hb,.opposite,comp⟩
      exact PolygonGluing.Generator.glue pair.identification (pairing_identification_mem valid pair) t

end SurfaceWordAlphabet

open LeanEval.Topology.ClassificationOfSurfaces FiniteCyclicPresentation
namespace PoincareCyclicFamily
open Set PoincareDiskFusion PoincareMarkedFusion
noncomputable section

def code {n : ℕ} : SignedDart (Fin n) → ℕ × Bool
  | .pos e => (e.val,true)
  | .neg e => (e.val,false)
theorem code_fst {n : ℕ} (d : SignedDart (Fin n)) : (code d).1 = (edgeOfDart d).val := by cases d <;> rfl
theorem code_inj {n : ℕ} : Function.Injective (code (n:=n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [code,Fin.ext_iff]
theorem flags {n : ℕ} (a b : SignedDart (Fin n)) (he : edgeOfDart b=edgeOfDart a) :
    b=a ↔ (code a).2=(code b).2 := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact (code_inj (Prod.ext (by simpa only [code_fst,he]) h.symm))

variable (P : FiniteCyclicPresentation)
def words : Ws := P.faces.map (List.map code)
def fi : P.Face ≃ Face (words P) := finCongr (by simp [words])
theorem word_eq (f : P.Face) : (words P).get (fi P f) = (P.boundary f).map code := by
  change (P.faces.map (List.map code))[f.val] = _
  rw [List.getElem_map]
  rfl
def oi : P.BoundaryOccurrence ≃ Occ (words P) :=
  Equiv.sigmaCongr (fi P) (fun f => finCongr (by rw [word_eq,List.length_map]))
theorem lab_oi (o : P.BoundaryOccurrence) : lab (oi P o) = code o.dart := by
  obtain ⟨f,i⟩ := o
  have hi : i.val < ((P.faces.map (List.map code))[f.val]).length := by
    simpa [boundary,List.get_eq_getElem] using i.isLt
  change (((P.faces.map (List.map code))[f.val])[i.val]'hi) = code (P.faces[f.val][i.val])
  simp only [List.getElem_map]

def pre₀ : P.PolygonalPreRealization ≃ₜ P.Face × D where
  toFun p := (p.1,disk _ p.2)
  invFun x := ⟨x.1,(disk _).symm x.2⟩
  left_inv p := by obtain ⟨i,x⟩ := p; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma (fun f => continuous_const.prodMk (disk (P.boundary f).length).continuous)
  continuous_invFun := continuous_prod_of_discrete_left.mpr (fun i => continuous_sigmaMk.comp (disk (P.boundary i).length).symm.continuous)

def pre : P.PolygonalPreRealization ≃ₜ X (words P) :=
  (pre₀ P).trans ((Homeomorph.mk (fi P) continuous_of_discreteTopology continuous_of_discreteTopology).prodCongr (.refl D))

theorem marked (o : P.BoundaryOccurrence) (t : I) :
    pre P ((P.occurrenceSide o).point t) = point (oi P o) t := by
  refine Prod.ext ?_ ?_
  · rfl
  · change disk _ (PolygonCell.side o.2 t) = z (((oi P o).2+t)/((words P).get (fi P o.1)).length)
    rw [disk_side,word_eq,List.length_map]
    rfl

def Pair (w : Ws) (x y : X w) := ∃ o p : Occ w, o≠p ∧ (lab o).1=(lab p).1 ∧ ∃ t : I,
  x = point o t ∧ y = point p (if (lab o).2=(lab p).2 then t else unitInterval.symm t)
theorem pair_raw (w : Ws) (x y : X w) : Pair w x y ↔ Raw w x y := by
  constructor
  · rintro ⟨o,p,hd,hl,t,rfl,rfl⟩
    refine ⟨o.2,p.2,?_,hl,t,rfl,?_⟩
    · by_contra! h
      exact hd (key_inj (Prod.ext (congrArg Fin.val h.1) h.2))
    · change z _ = z _
      have hcoe : ((if (lab o).2=(lab p).2 then t else unitInterval.symm t : I):ℝ) = (if (lab o).2=(lab p).2 then (t:ℝ) else 1-t) := by split <;> rfl
      exact congrArg (fun r : ℝ => z ((p.2+r)/(w.get p.1).length)) hcoe
  · rcases x with ⟨f,x⟩
    rcases y with ⟨g,y⟩
    rintro ⟨i,j,hd,hl,t,hx,hy⟩
    refine ⟨⟨f,i⟩,⟨g,j⟩,?_,hl,t,Prod.ext rfl hx,?_⟩
    · intro eq
      rcases hd with h|h
      · exact h (congrArg Sigma.fst eq)
      · exact h (congrArg (fun o : Occ _ => o.2.val) eq)
    · refine Prod.ext ?_ ?_
      · rfl
      change y = z ((j+((if (lab (⟨f,i⟩:Occ w)).2=(lab (⟨g,j⟩:Occ w)).2 then t else unitInterval.symm t : I):ℝ))/(w.get g).length)
      change y = z ((j+((if ((w.get f).get i).2=((w.get g).get j).2 then t else unitInterval.symm t : I):ℝ))/(w.get g).length)
      by_cases he : ((w.get f).get i).2=((w.get g).get j).2
      · simpa only [lab,if_pos he] using hy
      · simpa only [lab,if_neg he,unitInterval.coe_symm_eq] using hy

theorem compare (valid : P.IsSurfaceValid) (x y : P.PolygonalPreRealization) :
    PolygonGluing.Generator (P.polygonalIdentifications valid) x y ↔ Raw (words P) (pre P x) (pre P y) := by
  rw [SurfaceWordAlphabet.generator_iff,← pair_raw]
  constructor
  · rintro ⟨a,b,hd,hl,t,rfl,rfl⟩
    refine ⟨oi P a,oi P b,(oi P).injective.ne hd,?_,t,marked P a t,?_⟩
    · rw [lab_oi,lab_oi,code_fst,code_fst]
      exact congrArg Fin.val hl.symm
    · simp only [marked,lab_oi,flags a.dart b.dart hl]
  · rintro ⟨a,b,hd,hl,t,hx,hy⟩
    obtain ⟨a,rfl⟩ := (oi P).surjective a
    obtain ⟨b,rfl⟩ := (oi P).surjective b
    rw [lab_oi,lab_oi,code_fst,code_fst] at hl
    have hle : b.edge=a.edge := Fin.ext hl.symm
    refine ⟨a,b,fun h => hd (congrArg (oi P) h),hle,t,(pre P).injective (hx.trans (marked P a t).symm),?_⟩
    apply (pre P).injective
    simpa only [marked,flags a.dart b.dart hle,lab_oi] using hy

def surface (h : P.IsSurfaceValid) : P.PolygonalRealization h ≃ₜ Quot (Raw (words P)) :=
  (quotEqvGenHomeomorph _).symm.trans (Homeomorph.Quot.congr (pre P) (compare P h))


theorem count_all {n : ℕ} (faces : List (List (SignedDart (Fin n)))) (a : ℕ) :
    ((faces.map (List.map code)).flatten.filter (fun x => x.1==a)).length =
      ∑ f : Fin faces.length, (((faces.get f).map code).filter (fun x => x.1==a)).length := by
  induction faces with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.flatten_cons,List.filter_append,List.length_append,List.length_cons,Fin.sum_univ_succ,List.get_cons_zero,ih]
    rfl

theorem count_word {n : ℕ} (w : List (SignedDart (Fin n))) (a : Fin n) :
    ((w.map code).filter (fun x => x.1==a.val)).length = (w.map edgeOfDart).count a := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    by_cases h : edgeOfDart d=a
    · simp [List.filter_cons,code_fst,h,ih]
    · have ne : (edgeOfDart d).val ≠ a.val := fun hh => h (Fin.ext hh)
      simp [List.filter_cons,code_fst,h,ne,ih]

theorem cap (valid : P.IsSurfaceValid) (a : ℕ) :
    ((words P).flatten.filter (fun x => x.1==a)).length ≤ 2 := by
  change ((P.faces.map (List.map code)).flatten.filter _).length ≤ 2
  rw [count_all]
  by_cases h : a<P.edgeCount
  · let e : P.Edge := ⟨a,h⟩
    have eq : (∑ f : P.Face, (((P.faces.get f).map code).filter (fun x => x.1==a)).length) = P.edgeMultiplicity e := by
      exact Finset.sum_congr rfl (fun f _ => count_word (P.boundary f) e)
    rw [eq]
    rcases valid.2.2.2 e with hh|hh <;> omega
  · have hz (f : P.Face) : (((P.faces.get f).map code).filter (fun x => x.1==a)).length = 0 := by
      rw [← List.countP_eq_length_filter,List.countP_eq_zero]
      intro k hk
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hk
      simp only [code_fst,beq_iff_eq]
      have := (edgeOfDart d).isLt
      omega
    exact (Finset.sum_eq_zero (fun k _ => hz k)).trans_le (by decide)

theorem labels (valid : P.IsSurfaceValid) (conn : P.IsConnected) (tri : ∀ f, (P.boundary f).length=3) :
    words P ≠ [] ∧ (∀ u ∈ words P, u.length=3) ∧
    (∀ a, ((words P).flatten.filter (fun x => x.1==a)).length ≤ 2) ∧
    (∀ i j : Face (words P), Relation.ReflTransGen (fun i j : Face (words P) =>
      ∃ (e : ℕ) (a b : Bool), (e,a)∈(words P).get i ∧ (e,b)∈(words P).get j) i j) := by
  refine ⟨?_,?_,cap P valid,?_⟩
  · obtain ⟨f⟩ := conn.1
    exact List.ne_nil_of_length_pos (Nat.zero_lt_of_lt (fi P f).isLt)
  · intro u hu
    obtain ⟨i,rfl⟩ := List.get_of_mem hu
    obtain ⟨f,rfl⟩ := (fi P).surjective i
    rw [word_eq,List.length_map,tri]
  · intro i j
    obtain ⟨i,rfl⟩ := (fi P).surjective i
    obtain ⟨j,rfl⟩ := (fi P).surjective j
    apply (conn.2 i j).lift (fi P)
    rintro f g ⟨e,af,ag⟩
    obtain ⟨x,hx,hxe⟩ := List.mem_map.mp af
    obtain ⟨y,hy,hye⟩ := List.mem_map.mp ag
    refine ⟨e.val,(code x).2,(code y).2,?_,?_⟩
    · rw [word_eq]
      exact List.mem_map.mpr ⟨x,hx,Prod.ext (by simp [code_fst,hxe]) rfl⟩
    · rw [word_eq]
      exact List.mem_map.mpr ⟨y,hy,Prod.ext (by simp [code_fst,hye]) rfl⟩

end
end PoincareCyclicFamily


theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1.H1 := by
  intro M _ _ _ _ _ _ V _ _ F cards ⟨homeo⟩
  let T : LeanEval.Topology.ClassificationOfSurfaces.GeometricTriangulation M :=
    { Vertex := V, faces := F, faces_card := cards, homeo := homeo }
  obtain ⟨valid,conn⟩ := T.toFiniteCyclicPresentation_valid_and_connected T.surfaceIncidence
  obtain ⟨e⟩ := T.polygonalRealization_homeomorphic_of_surface valid
  let P := T.toFiniteCyclicPresentation
  obtain ⟨hne,hlen,hcap,hd⟩ := PoincareCyclicFamily.labels P valid conn T.cyclicBoundaryLength
  obtain ⟨w,hw,hcw,⟨E⟩⟩ := PoincareWholeFamily.merge (PoincareCyclicFamily.words P) hne hlen hcap hd
  exact Or.inr ⟨w,hw,hcw,⟨(((T.homeo.symm.trans e.symm).trans (PoincareCyclicFamily.surface P valid)).trans E)⟩⟩
