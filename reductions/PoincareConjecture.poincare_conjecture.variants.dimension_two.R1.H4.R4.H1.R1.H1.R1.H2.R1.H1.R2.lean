import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Joining a chart core to a triangulated neighborhood along a marked seam

H1 overlays two straight planar meshes. H2 cuts near a chart core, leaving an exterior
triangulation and a finite family of straight triangles in one boundary-faithful chart. It records
the exterior seam by its finite edges and their coordinate maps. H3 attaches two
abstract triangulations along such an affine seam, allowing both sides to subdivide.
-/
open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let face {V : Type} (p : V → E) (t : Finset V) := convexHull ℝ (p '' (t : Set V))
  let carrier {V : Type} (p : V → E) (T : Finset (Finset V)) := ⋃ t ∈ T, face p t
  let mesh {V : Type} [DecidableEq V] (p : V → E) (T : Finset (Finset V)) :=
    Function.Injective p ∧ (∀ t ∈ T, t.card = 3) ∧
      (∀ t ∈ T, AffineIndependent ℝ (fun v : t => p v)) ∧
      (∀ s ∈ T, ∀ t ∈ T, face p s ∩ face p t = face p (s ∩ t))
  let fits {V W : Type} (p : V → E) (T : Finset (Finset V)) (q : W → E) (U : Finset (Finset W)) :=
    ∀ t ∈ T, ∃ u ∈ U, face p t ⊆ face q u
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (p : V → E) (T : Finset (Finset V)) (q : W → E) (U : Finset (Finset W)),
    mesh p T → mesh q U →
      ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (r : Z → E) (A B : Finset (Finset Z)),
        mesh r (A ∪ B) ∧ carrier r (A ∪ B) = carrier p T ∪ carrier q U ∧
          carrier r A = carrier p T ∧ carrier r B = carrier q U ∧ fits r A p T ∧ fits r B q U

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
  let E := EuclideanSpace ℝ (Fin 2)
  let B := (modelWithCornersEuclideanHalfSpace 2).boundary M
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  let On {V : Type} [Fintype V] {F : Finset (Finset V)} (s : Finset V) (x : X V F) := ∀ v ∉ s, x.1 v = 0
  let Reg {V : Type} [Fintype V] (F : Finset (Finset V)) (e : X V F → M) := ∀ t ∈ F,
    ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (e x ∈ B ↔ On d x)
  ∀ {I : Type} [Fintype I] [DecidableEq I] (T : Finset (Finset I)) (u : X I T → M) (A O : Set M)
    (b : Bool) (h : O ≃ₜ D b), IsCompact A → A ⊆ interior (range u) → IsEmbedding u →
    (∀ t ∈ T, t.card = 3) → Reg T u → IsOpen O → (∀ y : O, y.1 ∈ B ↔ b = true ∧ (h y).1 0 = 0) →
    let K := Subtype.val '' {y : O | (h y).1 ∈ Metric.closedBall 0 (1/2)}
    IsCompact K ∧ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F P : Finset (Finset V)) (e : X V F → M)
      (k : V → E) (S : Finset (Fin 3 → E)), let J := ⋃ t ∈ S, convexHull ℝ (range t)
      let seam := {x : X V F | ∃ d ∈ P, On d x}
      let f (x : X V F) := ∑ v, x.1 v • k v
      ∃ c : J → M, (∀ t ∈ S, AffineIndependent ℝ t) ∧ J ⊆ {z | 0 ≤ z 0} ∧
        (∀ t ∈ F, t.card = 3) ∧ IsEmbedding e ∧ Reg F e ∧ IsEmbedding c ∧ (∀ z, c z ∈ B ↔ z.1 0 = 0) ∧
        (∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t) ∧ MapsTo f seam J ∧
        (∀ x z, e x = c z ↔ x ∈ seam ∧ f x = z.1) ∧ K ⊆ interior (range c) ∧ range c ⊆ O ∧
        range e \ O = range u \ O ∧ A ⊆ interior (range e ∪ range c)

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let face {V : Type} (p : V → E) (t : Finset V) := convexHull ℝ (p '' (t : Set V))
  let carrier {V : Type} (p : V → E) (T : Finset (Finset V)) := ⋃ t ∈ T, face p t
  let mesh {V : Type} [DecidableEq V] (p : V → E) (T : Finset (Finset V)) :=
    Function.Injective p ∧ (∀ t ∈ T, t.card = 3) ∧
      (∀ t ∈ T, AffineIndependent ℝ (fun v : t => p v)) ∧
      (∀ s ∈ T, ∀ t ∈ T, face p s ∩ face p t = face p (s ∩ t))
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) :=
    {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  let On {V : Type} [Fintype V] {F : Finset (Finset V)} (s : Finset V) (x : X V F) := ∀ v ∉ s, x.1 v = 0
  let Seam {V : Type} [Fintype V] (F P : Finset (Finset V)) := {x : X V F | ∃ d ∈ P, On d x}
  let draw {V : Type} [Fintype V] (k : V → E) {F : Finset (Finset V)} (x : X V F) := ∑ v, x.1 v • k v
  let edgeFaces {V : Type} (F P : Finset (Finset V)) :=
    ∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t
  let Regular {V : Type} [Fintype V] (F : Finset (Finset V)) (B : Set (X V F)) :=
    ∀ t ∈ F, ∃ b : Finset V, b ⊆ t ∧ b.card ≤ 2 ∧ ∀ x : X V F, On t x → (x ∈ B ↔ On b x)
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F P : Finset (Finset V)) (k : V → E) (B : Set (X V F))
      {Z : Type} [Fintype Z] [DecidableEq Z] (r : Z → E) (L : Finset (Finset Z)),
    (∀ t ∈ F, t.card = 3) → edgeFaces F P → Regular F B → mesh r L →
    carrier r L ⊆ {z | 0 ≤ z 0} → (∀ x ∈ Seam F P, draw k x ∈ carrier r L) →
    Set.InjOn (draw k) (Seam F P) →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C G : Finset (Finset W))
      (u : X W C ≃ₜ X V F) (v : X W G ≃ₜ carrier r L),
      (∀ s ∈ C ∪ G, s.card = 3) ∧
      (∀ x y, x.1 = y.1 ↔ u x ∈ Seam F P ∧ draw k (u x) = (v y).1) ∧
      Regular C (u ⁻¹' B) ∧ Regular G {y | (v y).1 0 = 0}

theorem triangulateFamily (overlay : H1) :
  let E := EuclideanSpace ℝ (Fin 2)
  let face {V : Type} (p : V → E) (t : Finset V) := convexHull ℝ (p '' (t : Set V))
  let carrier {V : Type} (p : V → E) (T : Finset (Finset V)) := ⋃ t ∈ T, face p t
  let mesh {V : Type} [DecidableEq V] (p : V → E) (T : Finset (Finset V)) :=
    Function.Injective p ∧ (∀ t ∈ T, t.card = 3) ∧
      (∀ t ∈ T, AffineIndependent ℝ (fun v : t => p v)) ∧
      (∀ s ∈ T, ∀ t ∈ T, face p s ∩ face p t = face p (s ∩ t))
  ∀ S : Finset (Fin 3 → E), (∀ t ∈ S, AffineIndependent ℝ t) →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (p : V → E) (F : Finset (Finset V)),
      mesh p F ∧ carrier p F = ⋃ t ∈ S, convexHull ℝ (range t) := by
  dsimp only
  intro S hS
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Fin 0, inferInstance, inferInstance, Fin.elim0, ∅, ?_, ?_⟩
    · exact ⟨fun x => Fin.elim0 x, by simp, by simp, by simp⟩
    · simp
  | @insert t S ht ih =>
    have hti := hS t (Finset.mem_insert_self t S)
    obtain ⟨V, vf, vd, p, U, hp, hU⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
    have hsingle : Function.Injective t ∧
        (∀ s ∈ ({Finset.univ} : Finset (Finset (Fin 3))), s.card = 3) ∧
        (∀ s ∈ ({Finset.univ} : Finset (Finset (Fin 3))), AffineIndependent ℝ (fun v : s => t v)) ∧
        (∀ s ∈ ({Finset.univ} : Finset (Finset (Fin 3))), ∀ u ∈ ({Finset.univ} : Finset (Finset (Fin 3))),
          convexHull ℝ (t '' (s : Set (Fin 3))) ∩ convexHull ℝ (t '' (u : Set (Fin 3))) =
          convexHull ℝ (t '' ((s ∩ u : Finset (Fin 3)) : Set (Fin 3)))) := by
      refine ⟨hti.injective, by simp, ?_, by simp⟩
      intro s hs
      exact hti.comp_embedding (Function.Embedding.subtype _)
    obtain ⟨Z, zf, zd, r, L, N, hmesh, hsupport, _, _, _, _⟩ := overlay t {Finset.univ} p U hsingle hp
    refine ⟨Z, zf, zd, r, L ∪ N, hmesh, ?_⟩
    apply hsupport.trans
    dsimp only
    rw [hU]
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, Finset.coe_univ, image_univ]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
    aesop

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1.H1 := by
  intro overlay cut attach M top haus conn comp atlas manifold
  dsimp only
  intro A K hA hK
  obtain ⟨compactA, V₀, vf₀, vd₀, F₀, e₀, card₀, emb₀, cover₀, val₀, reg₀⟩ := hA
  obtain ⟨b, O, hO, ch, hb, rfl⟩ := hK
  obtain ⟨compactK, V, vf, vd, F, P, e, k, S, c, htri, hhalf, hcard, he, heReg, hc,
    haxis, hedges, hmaps, hseam, coreCover, _, _, oldCover⟩ :=
    cut M F₀ e₀ A O b ch compactA cover₀ emb₀ card₀ reg₀ hO hb
  obtain ⟨Z, zf, zd, r, L, hmesh, hregion⟩ := triangulateFamily overlay S htri
  let h := Homeomorph.setCongr hregion
  let X := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  have hinj : Set.InjOn (fun x : X => ∑ v, x.1 v • k v) {x | ∃ d ∈ P, ∀ v ∉ d, x.1 v = 0} := by
    intro x hx y hy heq
    exact he.injective (((hseam x ⟨_, hmaps hx⟩).mpr ⟨hx, rfl⟩).trans
      (((hseam y ⟨_, hmaps hx⟩).mpr ⟨hy, heq.symm⟩).symm))
  obtain ⟨W, wf, wd, C, G, u, v, count, matchEdge, leftRegular, rightRegular⟩ := attach F P k
    (e ⁻¹' (modelWithCornersEuclideanHalfSpace 2).boundary M) r L hcard hedges heReg hmesh
    (hregion.le.trans hhalf) (fun x hx => hregion.ge (hmaps hx)) hinj
  refine ⟨compactK, W, wf, wd, C, G, e ∘ u, c ∘ h ∘ v, count, he.comp u.isEmbedding,
    hc.comp (h.isEmbedding.comp v.isEmbedding), ?_, leftRegular, ?_, ?_⟩
  · intro x y
    exact (matchEdge x y).trans (hseam (u x) (h (v y))).symm
  · intro t ht
    obtain ⟨b, hbt, hb, hface⟩ := rightRegular t ht
    exact ⟨b, hbt, hb, fun y hy => (haxis (h (v y))).trans (hface y hy)⟩
  · have wholeCover := Set.union_subset oldCover (coreCover.trans (interior_mono Set.subset_union_right))
    simpa only [Set.range_comp, v.surjective.range_eq, h.surjective.range_eq,
      u.surjective.range_eq, Set.image_univ] using wholeCover

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2
