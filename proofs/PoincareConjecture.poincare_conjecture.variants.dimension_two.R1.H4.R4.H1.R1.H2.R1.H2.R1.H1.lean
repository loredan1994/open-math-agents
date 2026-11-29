import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# The two-sided polygon with an inverse edge pair is a sphere

The Joukowski map sends a nonzero complex number to the sum of that number and its
reciprocal. Its two preimages of a finite value are the roots of a quadratic with constant
term one, so at least one lies in the closed unit disk. Within the disk, distinct roots
can occur together only on its boundary. Extending the map by infinity at zero gives a
continuous bijection from the quotient by reciprocal pairs to the one-point
compactification of the plane. The two half-circle edges identify exactly these pairs.
-/
namespace PoincareJoukowski
noncomputable section
open Filter Set Metric Complex
open scoped Topology OnePoint

abbrev Disk := Metric.closedBall (0 : ℂ) 1

def extended (z : ℂ) : OnePoint ℂ :=
  if z = 0 then ∞ else ((z + z⁻¹ : ℂ) : OnePoint ℂ)

theorem continuous_extended : Continuous extended := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : a = 0
  · subst a
    rw [continuousAt_iff_punctured_nhds]
    have hi : Tendsto (fun z : ℂ => ‖z‖⁻¹) (𝓝[≠] 0) atTop := by
      change Tendsto (fun z : ℂ => ‖z‖)⁻¹ _ _
      simpa only [sub_zero] using
        (tendsto_norm_sub_self_nhdsNE (0 : ℂ)).inv_tendsto_nhdsGT_zero
    have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < 1 :=
      (continuousAt_id.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by norm_num)).filter_mono
        nhdsWithin_le_nhds
    have hj : Tendsto (fun z : ℂ => z + z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
      intro c
      filter_upwards [hi.eventually_ge_atTop (c+1), hsmall] with z hz hz'
      have ht : ‖z⁻¹‖ ≤ ‖z+z⁻¹‖ + ‖z‖ := by
        calc ‖z⁻¹‖ = ‖(z+z⁻¹)-z‖ := by congr 1; ring
             _ ≤ _ := norm_sub_le _ _
      rw [norm_inv] at ht
      linarith
    have htop := OnePoint.tendsto_coe_infty.comp hj
    simp only [extended]
    apply htop.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    simp [extended,hn]
  · have hne : ∀ᶠ z in 𝓝 a, z ≠ 0 := eventually_ne_nhds ha
    have hc : ContinuousAt (fun z : ℂ => ((z+z⁻¹ : ℂ) : OnePoint ℂ)) a :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.add (continuousAt_id.inv₀ ha))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hne] with z hz
    simp [extended,hz]

theorem extended_eq_iff (x y : ℂ) : extended x = extended y ↔ x = y ∨ x*y=1 := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y=0 <;> simp [extended,hy,eq_comm]
  by_cases hy : y = 0
  · subst y
    simp [extended,hx]
  simp only [extended,if_neg hx,if_neg hy,OnePoint.coe_eq_coe]
  constructor
  · intro h
    field_simp [hx,hy] at h
    have fac : (x-y)*(x*y-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp fac with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | h)
    · rfl
    · have hi : y = x⁻¹ := by apply (mul_left_cancel₀ hx); simp [h,hx]
      rw [hi,inv_inv,add_comm]

theorem extended_surjective_disk : Function.Surjective (fun z : Disk => extended z.1) := by
  intro w
  induction w using OnePoint.rec with
  | infty => exact ⟨⟨0,by simp⟩,by simp [extended]⟩
  | coe u =>
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (u^2-4) (n := 2) (by decide)
    let x : ℂ := (u+d)/2
    let y : ℂ := (u-d)/2
    have hprod : x*y = 1 := by dsimp [x,y]; linear_combination -hd / 4
    have hsum : x+y = u := by dsimp [x,y]; ring
    have hx : x ≠ 0 := by rintro hz; simp [hz] at hprod
    have hy : y ≠ 0 := by rintro hz; simp [hz] at hprod
    have hxy : x⁻¹ = y := by apply (mul_left_cancel₀ hx); simp [hprod,hx]
    have hex : extended x = (u : OnePoint ℂ) := by simp [extended,hx,hxy,hsum]
    by_cases hnx : ‖x‖ ≤ 1
    · exact ⟨⟨x, by simpa [Metric.mem_closedBall,dist_zero_right] using hnx⟩, hex⟩
    · have hny : ‖y‖ ≤ 1 := by
        rw [← hxy,norm_inv]
        exact inv_le_one_of_one_le₀ (by linarith)
      exact ⟨⟨y,by simpa [Metric.mem_closedBall,dist_zero_right] using hny⟩,
        ((extended_eq_iff _ _).mpr (Or.inr hprod)).symm.trans hex⟩

def reciprocal (x y : Disk) : Prop := x.1 * y.1 = 1

theorem sphere_model :
    Nonempty (Quot reciprocal ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let f : Quot reciprocal → OnePoint ℂ :=
    Quot.lift (fun z : Disk => extended z.1) (fun _ _ h => (extended_eq_iff _ _).mpr (.inr h))
  have hinj : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ h
    rcases (extended_eq_iff x.1 y.1).mp h with eq | inv
    · exact congrArg (Quot.mk reciprocal) (Subtype.ext eq)
    · exact Quot.sound inv
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨x,hx⟩ := extended_surjective_disk w
    exact ⟨Quot.mk _ x,hx⟩
  have hcont : Continuous f := continuous_quot_lift _ (continuous_extended.comp continuous_subtype_val)
  let e := Equiv.ofBijective f ⟨hinj,hs⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := e) hcont).trans
    (onePointEquivSphereOfFinrankEq (by simp))⟩

def boundary (t : ℝ) : Disk :=
  ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩

theorem paired_product (s : ℝ) : (boundary (s/2)).1 * (boundary ((2-s)/2)).1 = 1 := by
  change (Real.fourierChar (s/2) : ℂ) * (Real.fourierChar ((2-s)/2) : ℂ) = 1
  rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, show s/2+(2-s)/2 = 1 by ring]
  simp [Real.fourierChar_apply',Circle.exp_two_pi]

theorem boundary_at_angle (t : ℝ) :
    (boundary ((t/Real.pi)/2)).1 = (Circle.exp t : ℂ) := by
  change (Real.fourierChar ((t/Real.pi)/2) : ℂ) = _
  rw [Real.fourierChar_apply',show 2*Real.pi*(t/Real.pi/2) = t by
    field_simp [Real.pi_ne_zero]]

theorem reciprocal_parameters {x y : Disk} (h : reciprocal x y) :
    ∃ s : Icc (0 : ℝ) 1,
      (x = boundary (s/2) ∧ y = boundary ((2-s)/2)) ∨
      (y = boundary (s/2) ∧ x = boundary ((2-s)/2)) := by
  change x.val * y.val = 1 at h
  have nhx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  have nhy : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
  have hnorm : ‖x.val‖ * ‖y.val‖ = 1 := by rw [← norm_mul,h,norm_one]
  have exactx : ‖x.val‖ = 1 := le_antisymm nhx (by
    have := mul_le_mul_of_nonneg_left nhy (norm_nonneg x.val)
    nlinarith)
  let c : Circle := ⟨x.val, mem_sphere_zero_iff_norm.mpr exactx⟩
  have hxarg : (Circle.exp x.val.arg : ℂ) = x.val := congrArg Subtype.val (Circle.exp_arg c)
  have hx0 : x.val ≠ 0 := by rintro hx; simp [hx] at h
  have hy0 : y.val ≠ 0 := by rintro hy; simp [hy] at h
  have hyinv : x.val⁻¹ = y.val := by apply mul_left_cancel₀ hx0; simp [hx0,h]
  rcases le_or_gt 0 x.val.arg with ha|ha
  · let s : Icc (0 : ℝ) 1 := ⟨x.val.arg/Real.pi,
      div_nonneg ha Real.pi_pos.le, (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩
    have hb : (boundary (s/2)).val = x.val := (boundary_at_angle _).trans hxarg
    have hc := paired_product s
    rw [hb] at hc
    exact ⟨s, Or.inl ⟨Subtype.ext hb.symm,Subtype.ext (mul_left_cancel₀ hx0 (h.trans hc.symm))⟩⟩
  · let s : Icc (0 : ℝ) 1 := ⟨-x.val.arg/Real.pi,
      div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).2 (by
        linarith [Complex.neg_pi_lt_arg x.val])⟩
    have hb : (boundary (s/2)).val = y.val := by
      calc _ = (Circle.exp (-x.val.arg) : ℂ) := boundary_at_angle _
           _ = y.val := by rw [Circle.exp_neg,Circle.coe_inv,hxarg,hyinv]
    have hc := paired_product s
    rw [hb] at hc
    have hrev : y.val*x.val = 1 := (mul_comm _ _).trans h
    exact ⟨s,Or.inr ⟨Subtype.ext hb.symm,Subtype.ext (mul_left_cancel₀ hy0 (hrev.trans hc.symm))⟩⟩

def edgeWord (w : List (ℕ × Bool)) (a b : Disk) : Prop :=
  ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = boundary ((i+t)/w.length) ∧
      b = boundary ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)

theorem inverse_bigon (e : ℕ) (sign : Bool) :
    Nonempty (Quot (edgeWord [(e,sign),(e,!sign)]) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have rel (x y : Disk) : edgeWord [(e,sign),(e,!sign)] x y ↔ reciprocal x y := by
    constructor
    · rintro ⟨i,j,hij,_,t,rfl,rfl⟩
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · cases sign <;> simpa [reciprocal,show (1:ℝ)+(1-t)=2-t by ring] using paired_product t
      · have hr := paired_product (1-t)
        cases sign <;>
          simpa [reciprocal,show (2:ℝ)-(1-t)=1+t by ring, mul_comm] using hr
    · intro h
      obtain ⟨s,hs|hs⟩ := reciprocal_parameters h
      · obtain ⟨rfl,rfl⟩ := hs
        refine ⟨0,1,by change (0 : Fin 2) ≠ 1; decide,rfl,s,?_,?_⟩
        · simp
        · cases sign <;> simp [show (1:ℝ)+(1-s)=2-s by ring]
      · obtain ⟨rfl,rfl⟩ := hs
        let t : Icc (0 : ℝ) 1 := ⟨1-s, by constructor <;> linarith [s.2.1,s.2.2]⟩
        refine ⟨1,0,by change (1 : Fin 2) ≠ 0; decide,rfl,t,?_,?_⟩
        · simp [t,show (1:ℝ)+(1-s)=2-s by ring]
        · cases sign <;> simp [t]
  obtain ⟨sphere⟩ := sphere_model
  exact ⟨(Homeomorph.Quot.congrRight rel).trans sphere⟩

end
end PoincareJoukowski

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1.H1 := by
  exact PoincareJoukowski.inverse_bigon
