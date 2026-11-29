import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-! Extending a rectified planar triangulation across a compact chart core. -/
open Set Topology Function
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

private theorem compact_chart_core (b : Bool) :
    let E := EuclideanSpace ℝ (Fin 2)
    let D := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
    IsCompact {z : D | z.1 ∈ Metric.closedBall 0 (1/2)} := by
  let E := EuclideanSpace ℝ (Fin 2)
  let D := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let K : Set D := {z | z.1 ∈ Metric.closedBall 0 (1/2)}
  change IsCompact K
  let L : Set E := Metric.closedBall 0 (1/2) ∩ {z | b = true → 0 ≤ z 0}
  have hclosed : IsClosed {p : E | b = true → 0 ≤ p 0} := by
    cases b with
    | false => simp
    | true => simpa using (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
  have eq : K = (Subtype.val : D → E) ⁻¹' L := by
    ext z
    refine ⟨fun hz => ⟨hz,?_⟩, And.left⟩
    rintro rfl
    exact z.2.2
  rw [eq]
  apply IsEmbedding.subtypeVal.isInducing.isCompact_preimage' ((isCompact_closedBall (0 : E) _).inter_right hclosed)
  rintro z ⟨hz,hs⟩
  have hb := Metric.closedBall_subset_ball (by norm_num : (1 : ℝ)/2 < 1) hz
  refine ⟨⟨z,?_⟩,rfl⟩
  cases b with
  | false => exact hb
  | true => exact ⟨hb, hs rfl⟩

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  ∀ (b : Bool) (K U : Set (D b)), IsCompact K → IsOpen U → K ⊆ U →
    ∃ S : Finset (Fin 3 → E), let J := ⋃ t ∈ S, convexHull ℝ (Set.range t)
      (∀ t ∈ S, AffineIndependent ℝ t) ∧ J ⊆ D b ∧
      K ⊆ interior ((Subtype.val : D b → E) ⁻¹' J) ∧ ((Subtype.val : D b → E) ⁻¹' J) ⊆ U

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  let PL {I : Type} [Fintype I] (G : Finset (Finset I)) (f : X I G → E) (M : Finset (I → ℝ)) :=
    ∀ t ∈ G, ∀ d ⊆ t, d.card ≤ 2 → ∀ a z : X I G, On d a → On d z →
      Disjoint (openSegment ℝ a.1 z.1) (M : Set (I → ℝ)) →
      ∃ A : (I → ℝ) →ᵃ[ℝ] E, ∀ y : X I G, y.1 ∈ segment ℝ a.1 z.1 → f y = A y.1
  ∀ (b : Bool) {I : Type} [Fintype I] [DecidableEq I] (G : Finset (Finset I)) (g : X I G → D b),
    (∀ t ∈ G, t.card = 3) → IsEmbedding g → reg G {y | b = true ∧ (g y).1 0 = 0} →
    ∃ (h : D b ≃ₜ D b) (S : Finset (Fin 3 → E)) (M : Finset (I → ℝ)),
      (∀ z, (b = true ∧ (h z).1 0 = 0) ↔ (b = true ∧ z.1 0 = 0)) ∧
      (∀ t ∈ S, AffineIndependent ℝ t) ∧
      (⋃ t ∈ S, convexHull ℝ (range t)) = range (fun y => (h (g y)).1) ∧
      PL G (fun y => (h (g y)).1) M

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  let PL {I : Type} [Fintype I] (G : Finset (Finset I)) (f : X I G → E) (M : Finset (I → ℝ)) :=
    ∀ t ∈ G, ∀ d ⊆ t, d.card ≤ 2 → ∀ a z : X I G, On d a → On d z →
      Disjoint (openSegment ℝ a.1 z.1) (M : Set (I → ℝ)) →
      ∃ A : (I → ℝ) →ᵃ[ℝ] E, ∀ y : X I G, y.1 ∈ segment ℝ a.1 z.1 → f y = A y.1
  ∀ {I : Type} [Fintype I] [DecidableEq I] (C G : Finset (Finset I)) (B : Set (X I C)) (f : X I G → E) (M),
    Disjoint C G → (∀ t ∈ C ∪ G, t.card = 3) → reg C B → PL G f M →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (F P : Finset (Finset W)) (v : X W F ≃ₜ X I C) (k : W → E),
      (∀ t ∈ F, t.card = 3) ∧ reg F (v ⁻¹' B) ∧
      (∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t) ∧
      (∀ x, (∃ d ∈ P, On d x) ↔ ∃ y : X I G, (v x).1 = y.1) ∧
      ∀ x (y : X I G), (v x).1 = y.1 → ∑ w, x.1 w • k w = f y

def H4 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  ∀ (b : Bool) (S : Finset (Fin 3 → E)), let J := ⋃ t ∈ S, convexHull ℝ (range t)
    (∀ t ∈ S, AffineIndependent ℝ t) → J ⊆ D b →
    ∃ (T : Finset (Fin 3 → E)) (a : E → E), let L := ⋃ t ∈ T, convexHull ℝ (range t)
      ∃ j : L ≃ₜ J, (∀ t ∈ T, AffineIndependent ℝ t) ∧ L ⊆ {z | 0 ≤ z 0} ∧
      (∀ z, (b = true ∧ (j z).1 0 = 0) ↔ z.1 0 = 0) ∧ (∀ z, a (j z).1 = z.1) ∧
      Injective a ∧ ∀ {V : Type} [Fintype V] (x : V → ℝ) (k : V → E), (∑ i, x i) = 1 →
        ∑ i, x i • a (k i) = a (∑ i, x i • k i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro patch rectify subdiv normalize b I _ _ C G g B dis card emb reg axis
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let D := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  obtain ⟨h,A,M,haxis,ha,hA,pl⟩ := rectify b G g (fun t ht => card t (Finset.mem_union_right _ ht)) emb axis
  obtain ⟨W,fw,dw,F,P,v,k,hf,hr,hp,he,hk⟩ := subdiv C G B (fun y => (h (g y)).1) M dis card reg pl
  let K : Set D := {z | z.1 ∈ Metric.closedBall 0 (1/2)}
  let U : Set D := {z | z.1 ∈ Metric.ball 0 (4/5)}
  have hcompact : IsCompact K := compact_chart_core b
  have hopen : IsOpen U := by
    change IsOpen ((Subtype.val : D → E) ⁻¹' (Metric.ball (0 : E) (4/5)))
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have hKU : K ⊆ U := fun z hz => Metric.closedBall_subset_ball (x := (0 : E)) (a := z.1) (by norm_num : (1 : ℝ)/2 < 4/5) hz
  obtain ⟨N,hn,hnD,hK,hU⟩ := patch b (h '' K) (h '' U) (hcompact.image h.continuous) (h.isOpenMap _ hopen) (image_mono hKU)
  let soup (S : Finset (Fin 3 → E)) := ⋃ t ∈ S, convexHull ℝ (range t)
  change soup A = range (fun y => (h (g y)).1) at hA
  let J := soup (A ∪ N)
  have hu : J = soup A ∪ soup N := by ext x; simp [J,soup,Finset.mem_union,or_and_right,exists_or]
  have hD : J ⊆ D := by
    rw [hu]
    refine union_subset ?_ hnD
    rw [hA]
    rintro _ ⟨y,rfl⟩
    exact (h (g y)).2
  have hai : ∀ t ∈ A ∪ N, AffineIndependent ℝ t := by
    intro t ht
    exact (Finset.mem_union.mp ht).elim (ha t) (hn t)
  obtain ⟨T,a,j,ht,hpos,hj,aj,ainj,aw⟩ := normalize b (A ∪ N) hai hD
  let i : J → D := fun z => ⟨z.1,hD z.2⟩
  let c := h.symm ∘ i ∘ j
  have hci (z) : h (c z) = i (j z) := h.apply_symm_apply _
  have hRange : range c = h ⁻¹' ((Subtype.val : D → E) ⁻¹' J) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (show (h (c z)).1 ∈ J from by rw [hci]; exact (j z).2)
    · intro hy
      refine ⟨j.symm ⟨(h y).1,hy⟩,?_⟩
      apply h.injective
      rw [hci,j.apply_symm_apply]
  refine ⟨W,fw,dw,F,P,v,fun w => a (k w),T,c,ht,hpos,hf,hr,?_,?_,hp,?_,?_,?_,?_,?_⟩
  · exact h.symm.isEmbedding.comp ((IsEmbedding.inclusion hD).comp j.isEmbedding)
  · intro z
    rw [← haxis (c z), hci]
    exact hj z
  · intro x hx
    obtain ⟨y,vy⟩ := (he x).mp hx
    have hy : (h (g y)).1 ∈ J := by rw [hu]; left; exact hA.symm ▸ mem_range_self y
    let z :=  j.symm ⟨(h (g y)).1,hy⟩
    have hz := aj z
    change a (j (j.symm ⟨(h (g y)).1,hy⟩)).1 = z.1 at hz
    rw [j.apply_symm_apply] at hz
    change (∑ w, x.1 w • a (k w)) ∈ _
    rw [aw x.1 k x.2.1.2,hk x y vy,hz]
    exact z.2
  · intro x z
    constructor
    · rintro ⟨y,vy,ey⟩
      refine ⟨(he x).mpr ⟨y,vy⟩,?_⟩
      change (∑ w, x.1 w • a (k w)) = z.1
      rw [aw x.1 k x.2.1.2,hk x y vy,ey,hci]
      exact aj z
    · rintro ⟨hx,ex⟩
      obtain ⟨y,hy⟩ := (he x).mp hx
      refine ⟨y,hy,h.injective (Subtype.ext ?_)⟩
      rw [hci]
      apply ainj
      rw [← hk x y hy,← aw x.1 k x.2.1.2]
      exact ex.trans (aj z).symm
  · rw [hRange]
    have hi : h ⁻¹' interior ((Subtype.val : D → E) ⁻¹' soup N) ⊆
        interior (h ⁻¹' ((Subtype.val : D → E) ⁻¹' J)) := by
      exact (isOpen_interior.preimage h.continuous).subset_interior_iff.mpr (fun x hx =>
        (show (h x).1 ∈ J from hu.symm ▸ Or.inr (interior_subset (s := (Subtype.val : D → E) ⁻¹' soup N) hx)))
    exact fun x hx => hi (hK ⟨x,hx,rfl⟩)
  · rw [hRange]
    rintro _ ⟨y,rfl⟩
    exact hu.symm ▸ Or.inl (hA.symm ▸ mem_range_self y)
  · rw [hRange]
    intro z hz
    rcases (show (h z).1 ∈ soup A ∪ soup N from hu ▸ hz) with ha' | hn'
    · obtain ⟨y,hy⟩ := hA ▸ ha'
      exact Or.inl ⟨y,h.injective (Subtype.ext hy)⟩
    · obtain ⟨x,hx,hxz⟩ := hU hn'
      obtain rfl := h.injective hxz
      exact Or.inr (Metric.ball_subset_closedBall (x := (0 : E)) (ε := (4 : ℝ)/5) hx)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
