import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# A triangle patch surrounding a compact chart core

Use the diamond with axis vertices at distance three quarters from the origin.
Its vertical diameter splits it into two closed triangles. On a half-disk
chart the right triangle alone suffices. The coordinates and their inverses
below identify these geometric pieces with the finite abstract realization.

The diamond construction and the estimate for the radius-one-half disk follow
the ClassificationOfSurfaces contributors' ChartPatch.lean, revision
e3c7230fe78d7b056a415d9ecae6f77887046b32, licensed under Apache 2.0.
-/

open Set Topology
namespace RadoCorePatch
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev V := Fin 4
def right : Finset V := {0, 1, 2}
def left : Finset V := {0, 1, 3}
def faces (half : Bool) : Finset (Finset V) := if half then {right} else {right, left}
def Domain (half : Bool) : Set E :=
  if half then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
def X (b : Bool) : Set (V → ℝ) :=
  {x | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ faces b, ∀ v ∉ t, x v = 0}

theorem shape : ∀ b, ∀ t ∈ faces b, t.card = 3 := by decide
theorem count : ∀ b, (faces b).card ≤ 2 := by decide

theorem nonneg {b} (x : X b) (i : V) : 0 ≤ x.1 i := x.2.1.1 i
theorem sum_one {b} (x : X b) : x.1 0 + x.1 1 + x.1 2 + x.1 3 = 1 := by
  simpa [Fin.sum_univ_four, add_assoc] using x.2.1.2
theorem side {b} (x : X b) : x.1 2 = 0 ∨ x.1 3 = 0 := by
  obtain ⟨t, ht, hs⟩ := x.2.2
  have choices : ∀ b, ∀ t ∈ faces b, t = right ∨ t = left := by decide
  rcases choices b t ht with rfl | rfl
  · exact Or.inr (hs 3 (by decide))
  · exact Or.inl (hs 2 (by decide))
theorem last_zero (x : X true) : x.1 3 = 0 := by
  obtain ⟨t, ht, hs⟩ := x.2.2
  have heq : t = right := Finset.mem_singleton.mp ht
  exact hs 3 (heq ▸ (by decide : (3 : V) ∉ right))

noncomputable def point {b} (x : X b) : E :=
  !₂[(3 / 4 : ℝ) * (x.1 2 - x.1 3), (3 / 4 : ℝ) * (x.1 0 - x.1 1)]

theorem point_l1 {b} (x : X b) : |point x 0| + |point x 1| ≤ 3 / 4 := by
  change |(3 / 4 : ℝ) * (x.1 2 - x.1 3)| + |(3 / 4 : ℝ) * (x.1 0 - x.1 1)| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
  have bound (i j : V) : |x.1 i - x.1 j| ≤ x.1 i + x.1 j := by
    exact abs_le.mpr ⟨by linarith [nonneg x i], by linarith [nonneg x j]⟩
  linarith [bound 2 3, bound 0 1, sum_one x]

theorem point_mem (b : Bool) (x : X b) : point x ∈ Domain b := by
  have hball : point x ∈ Metric.ball (0 : E) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have sq : ‖point x‖ ^ 2 = (point x 0) ^ 2 + (point x 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
    have norm_le : ‖point x‖ ≤ |point x 0| + |point x 1| := by
      nlinarith [sq_abs (point x 0), sq_abs (point x 1),
        mul_nonneg (abs_nonneg (point x 0)) (abs_nonneg (point x 1)),
        abs_nonneg (point x 0), abs_nonneg (point x 1), norm_nonneg (point x)]
    linarith [point_l1 x]
  cases b with
  | false => exact hball
  | true =>
    refine ⟨hball, ?_⟩
    change 0 ≤ (3 / 4 : ℝ) * (x.1 2 - x.1 3)
    rw [last_zero, sub_zero]
    exact mul_nonneg (by norm_num) (nonneg x 2)

noncomputable def chartPoint (b : Bool) (x : X b) : Domain b := ⟨point x, point_mem b x⟩

theorem point_injective (b : Bool) : Function.Injective (@point b) := by
  intro x y h
  have h0 := congrArg (fun p : E => p 0) h
  have h1 := congrArg (fun p : E => p 1) h
  change (3 / 4 : ℝ) * (x.1 2 - x.1 3) = (3 / 4 : ℝ) * (y.1 2 - y.1 3) at h0
  change (3 / 4 : ℝ) * (x.1 0 - x.1 1) = (3 / 4 : ℝ) * (y.1 0 - y.1 1) at h1
  apply Subtype.ext
  funext i
  have sx := sum_one x
  have sy := sum_one y
  have nx2 := nonneg x 2
  have nx3 := nonneg x 3
  have ny2 := nonneg y 2
  have ny3 := nonneg y 3
  rcases side x with hx | hx <;> rcases side y with hy | hy <;> fin_cases i <;> dsimp <;> linarith

theorem compact_X (b : Bool) : IsCompact (X b) := by
  have eqn : X b = stdSimplex ℝ V ∩ ⋃ t ∈ faces b, {x : V → ℝ | ∀ v ∉ t, x v = 0} := by
    ext x
    simp [X]
  apply (isCompact_stdSimplex ℝ V).of_isClosed_subset
  · rw [eqn]
    refine (isClosed_stdSimplex ℝ V).inter <| Set.Finite.isClosed_biUnion (faces b).finite_toSet ?_
    intro t _
    have h : {x : V → ℝ | ∀ v ∉ t, x v = 0} = ⋂ i ∈ {v : V | v ∉ t}, {x : V → ℝ | x i = 0} := by
      ext x
      simp
    rw [h]
    exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const
  · exact fun x hx => hx.1

theorem embed (b : Bool) : IsEmbedding (chartPoint b) := by
  haveI : CompactSpace (X b) := isCompact_iff_compactSpace.mp (compact_X b)
  have h : Continuous (@point b) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have coord (j : V) : Continuous (fun x : X b => x.1 j) := (continuous_apply j).comp continuous_subtype_val
    fin_cases i
    · exact continuous_const.mul ((coord 2).sub (coord 3))
    · exact continuous_const.mul ((coord 0).sub (coord 1))
  exact ((h.subtype_mk _).isClosedEmbedding (fun x y h => point_injective b (congrArg Subtype.val h))).isEmbedding

theorem core_l1 {x : E} (hx : x ∈ Metric.closedBall (0 : E) (1 / 2)) : |x 0| + |x 1| < 3 / 4 := by
  have hnorm : ‖x‖ ≤ 1 / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two]
  have bound : (|x 0| + |x 1|) ^ 2 ≤ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
  rw [← sq] at bound
  nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]

theorem interior_point_covered (b : Bool) (p : Domain b) (hp : |p.1 0| + |p.1 1| < 3 / 4) :
    p ∈ Set.range (chartPoint b) := by
  let r : ℝ := (4 / 3) * p.1 0
  let s : ℝ := (4 / 3) * p.1 1
  have bound : |r| + |s| < 1 := by
    simp only [r, s, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 / 3 by norm_num)]
    linarith
  let a : ℝ := max r 0
  let c : ℝ := max (-r) 0
  have split_abs : a + c = |r| := by
    by_cases hr : 0 ≤ r
    · simp [a, c, max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), abs_of_nonneg hr]
    · have hr' := le_of_not_ge hr
      simp [a, c, max_eq_right hr', max_eq_left (neg_nonneg.mpr hr'), abs_of_nonpos hr']
  have split_sub : a - c = r := by
    by_cases hr : 0 ≤ r
    · simp [a, c, max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
    · have hr' := le_of_not_ge hr
      simp [a, c, max_eq_right hr', max_eq_left (neg_nonneg.mpr hr')]
  let w : V → ℝ := ![(1 - |r| + s) / 2, (1 - |r| - s) / 2, a, c]
  have hw0 (i : V) : 0 ≤ w i := by
    fin_cases i <;> dsimp [w]
    · linarith [neg_le_abs s]
    · linarith [le_abs_self s]
    · exact le_max_right _ _
    · exact le_max_right _ _
  have hsum : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_four]
    linarith
  have hsupp : ∃ t ∈ faces b, ∀ v ∉ t, w v = 0 := by
    by_cases hr : 0 ≤ r
    · refine ⟨right, (by cases b <;> decide), ?_⟩
      intro v hv
      have v3 : v = 3 := by fin_cases v <;> first | rfl | exact False.elim (hv (by decide))
      subst v
      exact max_eq_right (neg_nonpos.mpr hr)
    · have hb : b = false := by
        cases b with
        | false => rfl
        | true => exact (hr (mul_nonneg (by norm_num) p.2.2)).elim
      refine ⟨left, hb ▸ (by decide : left ∈ faces false), ?_⟩
      intro v hv
      have v2 : v = 2 := by fin_cases v <;> first | rfl | exact False.elim (hv (by decide))
      subst v
      exact max_eq_right (le_of_not_ge hr)
  let x : X b := ⟨w, ⟨hw0, hsum⟩, hsupp⟩
  refine ⟨x, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · change (3 / 4 : ℝ) * (a - c) = p.1 0
    rw [split_sub]
    dsimp [r]
    ring
  · change (3 / 4 : ℝ) * ((1 - |r| + s) / 2 - (1 - |r| - s) / 2) = p.1 1
    dsimp [s]
    ring

theorem exposed_face (b : Bool) (t : Finset V) (ht : t ∈ faces b) :
    ∃ w : Finset V, w ⊆ t ∧ w.card ≤ 2 ∧
      ∀ x : X b, (∀ v ∉ t, x.1 v = 0) →
       (b = true ∧ (chartPoint b x).1 0 = 0 ↔ ∀ v ∉ w, x.1 v = 0) := by
  cases b with
  | false =>
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro x _
    constructor
    · rintro ⟨h, _⟩
      cases h
    · intro h
      have zero (v : V) := h v (Finset.notMem_empty v)
      have hh := sum_one x
      simp [zero] at hh
  | true =>
    have heq : t = right := Finset.mem_singleton.mp ht
    subst t
    refine ⟨{0, 1}, by decide, by decide, ?_⟩
    intro x _
    have equiv : (chartPoint true x).1 0 = 0 ↔ x.1 2 = 0 := by
      change (3 / 4 : ℝ) * (x.1 2 - x.1 3) = 0 ↔ _
      rw [last_zero, sub_zero]
      simp
    constructor
    · rintro ⟨_, hx⟩ v hv
      have : v = 2 ∨ v = 3 := by fin_cases v <;> first | decide | exact False.elim (hv (by decide))
      rcases this with rfl | rfl
      · exact equiv.mp hx
      · exact last_zero x
    · intro h
      exact ⟨rfl, equiv.mpr (h 2 (by decide))⟩

end RadoCorePatch
open RadoCorePatch

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1_H1_R1.H1]
  intro M top haus conn comp atlas manifold K hK
  obtain ⟨b, U, hU, h, bdy, rfl⟩ := hK
  let embedU : Domain b → M := fun p => (h.symm p).1
  have embU : IsOpenEmbedding embedU := hU.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
  let e : X b → M := embedU ∘ chartPoint b
  have emb : IsEmbedding e := embU.isEmbedding.comp (embed b)
  let small : Set (Domain b) := {p | p.1 ∈ Metric.closedBall (0 : E) (1 / 2)}
  have subset_model : ∀ p : E, p ∈ Metric.closedBall (0 : E) (1 / 2) →
      (b = true → 0 ≤ p 0) → p ∈ Domain b := by
    intro p hp hp0
    have ball := Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hp
    cases b with
    | false => exact ball
    | true => exact ⟨ball, hp0 rfl⟩
  have small_compact : IsCompact small := by
    let C : Set E := Metric.closedBall 0 (1 / 2) ∩ {p | b = true → 0 ≤ p 0}
    have cclosed : IsClosed {p : E | b = true → 0 ≤ p 0} := by
      cases b with
      | false => simpa using (isClosed_univ : IsClosed (Set.univ : Set E))
      | true =>
        simpa using (isClosed_le continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
    have ccompact : IsCompact C := (isCompact_closedBall (0 : E) (1 / 2)).inter_right cclosed
    have hsmall : small = (Subtype.val : Domain b → E) ⁻¹' C := by
      ext p
      constructor
      · intro hp
        refine ⟨hp, ?_⟩
        intro hb
        subst b
        exact p.2.2
      · intro hp
        exact hp.1
    rw [hsmall]
    apply IsEmbedding.subtypeVal.isInducing.isCompact_preimage' ccompact
    rintro p ⟨hp, hp0⟩
    exact ⟨⟨p, subset_model p hp hp0⟩, rfl⟩
  have core_eq : Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}
      = embedU '' small := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨h u, hu, congrArg Subtype.val (h.symm_apply_apply u)⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨h.symm p, ?_, rfl⟩
      change (h (h.symm p)).1 ∈ Metric.closedBall (0 : E) (1 / 2)
      exact (congrArg (fun q : Domain b => q.1 ∈ Metric.closedBall (0 : E) (1 / 2)) (h.apply_symm_apply p)).mpr hp
  rw [core_eq]
  refine ⟨small_compact.image embU.continuous, V, inferInstance, inferInstance, faces b, e,
    shape b, emb, ?_, ?_, ?_⟩
  · let O : Set (Domain b) := {p | |p.1 0| + |p.1 1| < 3 / 4}
    have co (i : Fin 2) : Continuous (fun p : Domain b => p.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_subtype_val
    have hO : IsOpen O := isOpen_lt ((co 0).abs.add (co 1).abs) continuous_const
    have fits : embedU '' O ⊆ Set.range e := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ := interior_point_covered b p hp
      exact ⟨x, rfl⟩
    exact (Set.image_mono (fun p hp => core_l1 hp : small ⊆ O)).trans
      (interior_maximal fits (embU.isOpenMap O hO))
  · intro d _
    exact (Finset.card_filter_le _ _).trans (count b)
  · intro t ht
    obtain ⟨w, hw, hc, rest⟩ := exposed_face b t ht
    refine ⟨w, hw, hc, ?_⟩
    intro x hxt
    have hb := bdy (h.symm (chartPoint b x))
    have bridge := congrArg (fun q : Domain b => b = true ∧ q.1 0 = 0) (h.apply_symm_apply (chartPoint b x))
    exact hb.trans ((iff_of_eq bridge).trans (rest x hxt))
