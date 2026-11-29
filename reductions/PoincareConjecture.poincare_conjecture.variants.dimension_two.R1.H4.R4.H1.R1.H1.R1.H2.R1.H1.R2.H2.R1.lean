import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
# Localizing an exterior chart cut

A fine subdivision separates the exterior faces from a closed chart collar.
Any triangles removed from the exterior now lie wholly in the chart. The remaining
extension in H2 takes place in the standard disk or half disk. It adds points only
inside the collar and prescribes the parametrization of the common edges.
-/
open Set Function Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M],
    let B := (modelWithCornersEuclideanHalfSpace 2).boundary M
    ∀ {I : Type} [Fintype I] [DecidableEq I] T (u : X I T → M) (H O : Set M),
    (∀ t ∈ T, t.card = 3) → IsEmbedding u → reg T (u ⁻¹' B) → IsClosed H → IsOpen O → H ⊆ O →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C G : Finset (Finset V)) (e : X V (C ∪ G) → M),
    Disjoint C G ∧ (∀ t ∈ C ∪ G, t.card = 3) ∧ IsEmbedding e ∧ range e = range u ∧ reg (C ∪ G) (e ⁻¹' B) ∧
    (∀ t ∈ C, ∀ x, On t x → e x ∉ H) ∧ ∀ t ∈ G, ∀ x, On t x → e x ∈ O

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ i ∉ t, x i = 0}
  let On {V : Type} [Fintype V] {F} (d : Finset V) (x : X V F) := ∀ i ∉ d, x.1 i = 0
  let reg {V : Type} [Fintype V] F (B : Set (X V F)) := ∀ t ∈ F, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x, On t x → (x ∈ B ↔ On d x)
  ∀ (b : Bool) {I : Type} [Fintype I] [DecidableEq I] (C G : Finset (Finset I)) (g : X I G → D b) (B : Set (X I C)),
    Disjoint C G → (∀ t ∈ C ∪ G, t.card = 3) → IsEmbedding g → reg C B → reg G {y | b = true ∧ (g y).1 0 = 0} →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (F P : Finset (Finset W)) (v : X W F ≃ₜ X I C)
      (k : W → E) (S : Finset (Fin 3 → E)), let J := ⋃ t ∈ S, convexHull ℝ (range t)
      let edge := {x : X W F | ∃ d ∈ P, On d x}
      let f (x : X W F) := ∑ w, x.1 w • k w
      ∃ c : J → D b, (∀ t ∈ S, AffineIndependent ℝ t) ∧ J ⊆ {z | 0 ≤ z 0} ∧
      (∀ t ∈ F, t.card = 3) ∧ reg F (v ⁻¹' B) ∧ IsEmbedding c ∧ (∀ z, (b = true ∧ (c z).1 0 = 0) ↔ z.1 0 = 0) ∧
      (∀ d ∈ P, d.Nonempty ∧ d.card ≤ 2 ∧ ∃ t ∈ F, d ⊆ t) ∧ MapsTo f edge J ∧
      (∀ x z, (∃ y, (v x).1 = y.1 ∧ g y = c z) ↔ x ∈ edge ∧ f x = z.1) ∧
      {z : D b | z.1 ∈ Metric.closedBall 0 (1/2)} ⊆ interior (range c) ∧
      range g ⊆ range c ∧ range c ⊆ range g ∪ {z | z.1 ∈ Metric.closedBall 0 (4/5)}

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  ∀ (b : Bool) (r : ℝ), r < 1 → IsCompact {z : D b | z.1 ∈ Metric.closedBall 0 r}

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro split fill compactModel M top haus conn comp atlas man
  dsimp only
  intro I fi di T u A O b h hA aOld hu hT br hO faithful
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let X (V : Type) [Fintype V] (F : Finset (Finset V)) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ j ∉ t, x j = 0}
  let B := (modelWithCornersEuclideanHalfSpace 2).boundary M
  let z (p : D b) : M := (h.symm p).1
  have openZ : IsOpenEmbedding z := hO.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
  let ballD (r : ℝ) := {p : D b | p.1 ∈ Metric.closedBall 0 r}
  let collar := z '' ballD (4/5)
  have hc : IsCompact collar := (compactModel b (4/5) (by norm_num)).image openZ.continuous
  have hco : collar ⊆ O := fun _ ⟨p,_,h'⟩ ↦ h' ▸ (h.symm p).2
  have small : Subtype.val '' {y : O | (h y).1 ∈ Metric.closedBall 0 (1/2)} = z '' ballD (1/2) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨h q,hq,congrArg Subtype.val (h.symm_apply_apply q)⟩
    · rintro ⟨q,hq,rfl⟩
      refine ⟨h.symm q,?_,rfl⟩
      change (h (h.symm q)).1 ∈ Metric.closedBall 0 (1/2)
      rw [h.apply_symm_apply]
      exact hq
  constructor
  · rw [small]
    exact (compactModel b (1/2) (by norm_num)).image openZ.continuous
  obtain ⟨V,fv,dv,C,G,m,hdis,hcard,hem,hr,reg,away,inside⟩ :=
    split M T u collar O hT hu br hc.isClosed hO hco
  have sub {T : Finset (Finset V)} (ht : T ⊆ C ∪ G) : X V T ⊆ X V (C ∪ G) :=
    fun x hx ↦ ⟨hx.1, let ⟨s,hs,hx⟩ := hx.2; ⟨s,ht hs,hx⟩⟩
  let iC := Set.inclusion (sub (T := C) Finset.subset_union_left)
  let iG := Set.inclusion (sub (T := G) Finset.subset_union_right)
  let out := m ∘ iC
  let inn := m ∘ iG
  have mout : IsEmbedding out := hem.comp (IsEmbedding.inclusion _)
  have minn : IsEmbedding inn := hem.comp (IsEmbedding.inclusion _)
  have memO (y : X V G) : inn y ∈ O := by
    obtain ⟨s,hs,hx⟩ := y.2.2
    exact inside s hs (iG y) hx
  have avoid (x : X V C) : out x ∉ collar := by
    obtain ⟨s,hs,hx⟩ := x.2.2
    exact away s hs (iC x) hx
  let g (y : X V G) : D b := h ⟨inn y,memO y⟩
  have hge : IsEmbedding g := h.isEmbedding.comp (minn.codRestrict O memO)
  have gval (y) : z (g y) = inn y := congrArg Subtype.val (h.symm_apply_apply _)
  have outerReg : ∀ t ∈ C, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x : X V C, (∀ j ∉ t, x.1 j = 0) → (out x ∈ B ↔ ∀ j ∉ d, x.1 j = 0) := by
    intro t ht
    obtain ⟨d,hd,hn,hh⟩ := reg t (Finset.mem_union_left _ ht)
    exact ⟨d,hd,hn, fun x hx ↦ hh (iC x) hx⟩
  have innerReg : ∀ t ∈ G, ∃ d ⊆ t, d.card ≤ 2 ∧ ∀ x : X V G, (∀ j ∉ t, x.1 j = 0) →
      ((b = true ∧ (g x).1 0 = 0) ↔ ∀ j ∉ d, x.1 j = 0) := by
    intro t ht
    obtain ⟨d,hd,hn,hh⟩ := reg t (Finset.mem_union_right _ ht)
    exact ⟨d,hd,hn, fun x hx ↦ (faithful ⟨inn x,memO x⟩).symm.trans (hh (iG x) hx)⟩
  obtain ⟨W,fw,dw,F,P,v,k,S,c,aff,pos,fc,rb,emb,ax,edge,hmap,agree,core,covers,smallRange⟩ :=
    fill b C G g (out ⁻¹' B) hdis hcard hge outerReg innerReg
  have ranges : range out ∪ range inn = range m := by
    ext p
    constructor
    · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
      · exact ⟨iC x,rfl⟩
      · exact ⟨iG y,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨t,ht,hx⟩ := x.2.2
      rcases Finset.mem_union.mp ht with ht | ht
      · exact Or.inl ⟨⟨x.1,x.2.1,t,ht,hx⟩,rfl⟩
      · exact Or.inr ⟨⟨x.1,x.2.1,t,ht,hx⟩,rfl⟩
  have ro : range (out ∘ v) = range out := by rw [range_comp,v.surjective.range_eq,image_univ]
  refine ⟨W,fw,dw,F,P,out ∘ v,k,S,z ∘ c,aff,pos,fc,mout.comp v.isEmbedding,rb,
    openZ.isEmbedding.comp emb,?_,edge,hmap,?_,?_,?_,?_,?_⟩
  · intro p
    exact (faithful (h.symm (c p))).trans (by simpa only [h.apply_symm_apply] using ax p)
  · intro x p
    rw [← agree]
    constructor
    · intro heq
      rcases smallRange (show c p ∈ range c from ⟨p,rfl⟩) with ⟨y,hy⟩ | hh
      · refine ⟨y,?_,hy⟩
        have he : m (iC (v x)) = m (iG y) := heq.trans ((congrArg z hy).symm.trans (gval y))
        exact congrArg Subtype.val (hem.injective he)
      · exact (avoid (v x) ⟨c p,hh,heq.symm⟩).elim
    · rintro ⟨y,hy,hp⟩
      have he : iC (v x) = iG y := Subtype.ext hy
      exact (congrArg m he).trans ((gval y).symm.trans (congrArg z hp))
  · rw [small]
    apply Set.image_subset_iff.mpr
    intro y hy
    have hsubset : z '' interior (range c) ⊆ range (z ∘ c) := by
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨p,rfl⟩ := interior_subset hp
      exact ⟨p,rfl⟩
    exact interior_maximal hsubset (openZ.isOpenMap _ isOpen_interior) ⟨y,core hy,rfl⟩
  · rintro _ ⟨p,rfl⟩
    exact (h.symm (c p)).2
  · rw [ro,← hr,← ranges,Set.union_sdiff_distrib]
    have h : range inn ⊆ O := by rintro _ ⟨y,rfl⟩; exact memO y
    rw [Set.sdiff_eq_empty.mpr h,Set.union_empty]
  · apply aOld.trans
    apply interior_mono
    rw [ro,← hr,← ranges]
    apply Set.union_subset_union_right
    rintro _ ⟨y,rfl⟩
    obtain ⟨p,he⟩ := covers (show g y ∈ range g from ⟨y,rfl⟩)
    exact ⟨p,(congrArg z he).trans (gval y)⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
