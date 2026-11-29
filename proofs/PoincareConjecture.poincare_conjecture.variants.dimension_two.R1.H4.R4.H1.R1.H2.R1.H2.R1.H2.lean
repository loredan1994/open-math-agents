import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Folding a proper inverse pair

Put the two adjacent edges on the radial sides of a triangle. After these sides are
identified, the remaining perimeter parametrizes a unit disk in the order in which
the surviving sides occur.
-/
open Set
namespace PoincareCancelFolding

/-- The triangular disk with its two radial sides matched is a disk whose base traces its circle. -/
def H1 : Prop :=
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  ∃ h : Quot S ≃ₜ D, ∀ t : I, (h (base t)).val = (Real.fourierChar t : ℂ)

/-- Straighten the inverse edges to the radial sides and place the surviving sides on the base. -/
def H2 : Prop :=
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let g (t : ℝ) := base (projIcc 0 1 zero_le_one t)
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  ∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool),
    let w := l ++ (e,b) :: (e,!b) :: r
    (l ≠ [] ∨ r ≠ []) → (∀ a, (w.filter (fun s => s.1 == a)).length ≤ 2) →
    ∃ v : List (ℕ × Bool), v.length < w.length ∧ v ≠ [] ∧
      (∀ a, (v.filter (fun s => s.1 == a)).length ≤ 2) ∧
      Nonempty (Quot (R z w) ≃ₜ Quot (R g v))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1.H2 := by
  intro hfold hcut
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let g (t : ℝ) := base (projIcc 0 1 zero_le_one t)
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  obtain ⟨h, hm⟩ := hfold
  have mark (t : ℝ) (ht : t ∈ I) : h (g t) = z t := by
    apply Subtype.ext
    change (h (base (projIcc 0 1 zero_le_one t))).val = (Real.fourierChar t : ℂ)
    rw [projIcc_of_mem zero_le_one ht]
    exact hm (⟨t,ht⟩ : I)
  intro l r e b w hrest hcap
  obtain ⟨v,hlt,hv,hcv,⟨E⟩⟩ := hcut l r e b hrest hcap
  refine ⟨v,hlt,hv,hcv,⟨E.trans (Homeomorph.Quot.congr h ?_)⟩⟩
  change ∀ x y, R g v x y ↔ R z v (h x) (h y)
  have bounded (i : Fin v.length) (t : ℝ) (ht : t ∈ I) : ((i:ℝ)+t)/v.length ∈ I := by
    have hi : (i:ℝ)+1 ≤ v.length := by exact_mod_cast i.isLt
    have hpos : (0:ℝ) < v.length := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact ⟨div_nonneg (by positivity [ht.1]) hpos.le,(div_le_one hpos).mpr (by linarith [ht.2])⟩
  have flip (i j : Fin v.length) (t : I) :
      (if (v.get i).2 = (v.get j).2 then (t:ℝ) else 1-t) ∈ I := by
    split
    · exact t.2
    · exact ⟨sub_nonneg.mpr t.2.2,sub_le_self _ t.2.1⟩
  intro x y
  constructor
  · rintro ⟨i,j,hd,hn,t,rfl,rfl⟩
    exact ⟨i,j,hd,hn,t,mark _ (bounded i t t.2),mark _ (bounded j _ (flip i j t))⟩
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,hd,hn,t,h.injective (hx.trans (mark _ (bounded i t t.2)).symm),
      h.injective (hy.trans (mark _ (bounded j _ (flip i j t))).symm)⟩

end PoincareCancelFolding

/-!
# Rotate the inverse pair to the beginning of the polygon

Moving the prefix past the inverse pair also moves it behind the suffix. The
rotation preserves edge multiplicity and reduces straightening to a pair at the origin.
-/
open Set
namespace PoincareCancelRotation

/-- A one-side rotation of the signed perimeter induces a homeomorphism of its quotient. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  ∀ (a : ℕ × Bool) (w : List (ℕ × Bool)), Nonempty (Quot (R z (a::w)) ≃ₜ Quot (R z (w++[a])))

/-- Straighten an inverse pair displayed at the beginning of the perimeter. -/
def H2 : Prop :=
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let g (t : ℝ) := base (projIcc 0 1 zero_le_one t)
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  ∀ (s : List (ℕ × Bool)) (e : ℕ) (b : Bool),
    let w := (e,b) :: (e,!b) :: s
    s ≠ [] → (∀ a, (w.filter (fun s => s.1 == a)).length ≤ 2) →
    ∃ v : List (ℕ × Bool), v.length < w.length ∧ v ≠ [] ∧
      (∀ a, (v.filter (fun k => k.1 == a)).length ≤ 2) ∧
      Nonempty (Quot (R z w) ≃ₜ Quot (R g v))

theorem main : H1 → H2 → PoincareCancelFolding.H2 := by
  intro rot cut
  let I := Icc (0 : ℝ) 1
  let T := {x : I × I // x.2 ≤ x.1}
  let S (x y : T) := (x.1.1 : ℝ) = y.1.1 ∧ (x.1.2 : ℝ) = 0 ∧ (y.1.2 : ℝ) = y.1.1
  let base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let g (t : ℝ) := base (projIcc 0 1 zero_le_one t)
  let R {X : Type} (q : ℝ → X) (w : List (ℕ × Bool)) (x y : X) :=
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, x = q ((i+t)/w.length) ∧
      y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
  let Q (w : List (ℕ × Bool)) := Quot (R z w)
  have move (l r : List (ℕ × Bool)) : Nonempty (Q (l++r) ≃ₜ Q (r++l)) := by
    induction l generalizing r with
    | nil => rw [List.nil_append,List.append_nil]; exact ⟨Homeomorph.refl _⟩
    | cons a l ih =>
      obtain ⟨f⟩ := rot a (l++r)
      obtain ⟨k⟩ := ih (r++[a])
      rw [List.append_assoc] at f
      rw [List.append_assoc,List.singleton_append] at k
      exact ⟨f.trans k⟩
  intro l r e b w hrest hcap
  let s := r++l
  let u := (e,b)::(e,!b)::s
  have hs : s ≠ [] := by
    intro h
    obtain ⟨hr,hl⟩ := List.append_eq_nil_iff.mp h
    exact hrest.elim (fun f => f hl) (fun f => f hr)
  have hcu : ∀ a, (u.filter (fun k => k.1 == a)).length ≤ 2 := by
    intro a
    have hp : w.Perm u := by
      simpa [w,u,s] using List.perm_append_comm (l₁ := l) (l₂ := (e,b)::(e,!b)::r)
    simpa only [(hp.filter _).length_eq] using hcap a
  obtain ⟨v,hlt,hv,hcv,⟨E⟩⟩ := cut s e b hs hcu
  have hl : u.length = w.length := by simp [u,w,s]; omega
  obtain ⟨f⟩ := move l ((e,b)::(e,!b)::r)
  exact ⟨v,hl ▸ hlt,hv,hcv,⟨f.trans E⟩⟩

end PoincareCancelRotation

/-!
# Folding two sides of a triangle

For radial coordinate r and transverse coordinate u between zero and r, the map wraps
the interval from zero to r around the circle of radius r. The only doubled values are
on the radial seam. The base of the triangle parametrizes the entire boundary circle.
-/
namespace PoincareTriangleFold
noncomputable section
open Set Metric Complex Filter
open scoped Topology

abbrev I := Icc (0 : ℝ) 1
abbrev Triangle := {x : I × I // x.2 ≤ x.1}
abbrev Disk := Metric.closedBall (0 : ℂ) 1
def radius (x : Triangle) : ℝ := x.1.1
def transverse (x : Triangle) : ℝ := x.1.2

theorem ranges (x : Triangle) :
    0 ≤ transverse x ∧ transverse x ≤ radius x ∧ radius x ≤ 1 :=
  ⟨x.1.2.2.1,x.2,x.1.1.2.2⟩

def polar (x : Triangle) : ℂ :=
  (radius x : ℂ) * (Real.fourierChar (transverse x / radius x) : ℂ)

theorem norm_polar (x : Triangle) : ‖polar x‖ = radius x := by
  rw [polar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ radius x from x.1.1.2.1)]

theorem continuous_polar : Continuous polar := by
  have hr : Continuous radius := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hu : Continuous transverse := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  rw [continuous_iff_continuousAt]
  intro a
  by_cases h : radius a = 0
  · have hz : polar a = 0 := by simp [polar,h]
    change Tendsto polar (𝓝 a) (𝓝 (polar a))
    rw [hz, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_polar]
    rw [← h]
    exact hr.continuousAt.tendsto
  · exact (Complex.continuous_ofReal.comp hr).continuousAt.mul
      ((continuous_subtype_val.comp Real.continuous_fourierChar).continuousAt.comp
        (hu.continuousAt.div hr.continuousAt h))

def fold (x : Triangle) : Disk := ⟨polar x, by
  rw [Metric.mem_closedBall,dist_zero_right,norm_polar]
  exact (ranges x).2.2⟩

def seam (x y : Triangle) : Prop :=
  radius x = radius y ∧ transverse x = 0 ∧ transverse y = radius y

theorem exp_unit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (h : Real.fourierChar a = Real.fourierChar b) :
    a = b ∨ (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) := by
  simp only [Real.fourierChar_apply', Circle.exp_eq_exp] at h
  obtain ⟨k,hk⟩ := h
  have h' : a = b + (k : ℝ) := by
    nlinarith [Real.pi_pos]
  have hb1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith [ha.1,hb.2] : (-1 : ℝ) ≤ k)
  have hb2 : k ≤ (1 : ℤ) := by exact_mod_cast (by linarith [ha.2,hb.1] : (k : ℝ) ≤ 1)
  interval_cases k <;> norm_num at h' <;> rcases ha with ⟨ha,ha'⟩ <;> rcases hb with ⟨hb,hb'⟩
  · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
  · exact Or.inl h'
  · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)

theorem fold_eq_of_seam {x y : Triangle} (h : seam x y) : fold x = fold y := by
  rcases h with ⟨hr,hx,hy⟩
  apply Subtype.ext
  change (radius x : ℂ) * (Real.fourierChar (transverse x / radius x) : ℂ) =
    (radius y : ℂ) * (Real.fourierChar (transverse y / radius y) : ℂ)
  rw [hr,hx,hy,zero_div]
  by_cases hh : radius y = 0
  · simp [hh]
  · simp [hh,Real.fourierChar_apply',Circle.exp_two_pi]

theorem triangle_ext {x y : Triangle} (hr : radius x = radius y)
    (hu : transverse x = transverse y) : x = y :=
  Subtype.ext (Prod.ext (Subtype.ext hr) (Subtype.ext hu))

theorem fold_fiber {x y : Triangle} (h : fold x = fold y) :
    x = y ∨ seam x y ∨ seam y x := by
  have hv : polar x = polar y := congrArg Subtype.val h
  have hr : radius x = radius y := by simpa only [norm_polar] using congrArg norm hv
  obtain ⟨hx,hxr,_⟩ := ranges x
  obtain ⟨hy,hyr,_⟩ := ranges y
  by_cases hz : radius y = 0
  · exact Or.inl (triangle_ext hr (by linarith))
  · have hp : 0 < radius y := by positivity [y.1.1.2.1]
    have hm : (radius y : ℂ) ≠ 0 := by exact_mod_cast hz
    dsimp [polar] at hv
    rw [hr] at hv
    have he := Circle.coe_inj.mp (mul_left_cancel₀ hm hv)
    rw [hr] at hxr
    rcases exp_unit ⟨div_nonneg hx hp.le,(div_le_one hp).mpr hxr⟩
      ⟨div_nonneg hy hp.le,(div_le_one hp).mpr hyr⟩ he with heq|hh|hh
    · exact Or.inl (triangle_ext hr ((div_left_inj' hz).mp heq))
    · exact Or.inr (Or.inl ⟨hr,(div_eq_zero_iff.mp hh.1).resolve_right hz,(div_eq_one_iff_eq hz).mp hh.2⟩)
    · exact Or.inr (Or.inr ⟨hr.symm,(div_eq_zero_iff.mp hh.1).resolve_right hz,
        (by rw [hr]; exact (div_eq_one_iff_eq hz).mp hh.2)⟩)

theorem fold_surjective : Function.Surjective fold := by
  intro z
  have hz : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.2
  by_cases hz0 : z.val = 0
  · exact ⟨⟨(0,0),le_rfl⟩,Subtype.ext (by simp [fold,polar,radius,transverse,hz0])⟩
  have hr : 0 < ‖z.val‖ := norm_pos_iff.mpr hz0
  let c : Circle := ⟨z.val / (‖z.val‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by simp [hr.ne'])⟩
  obtain ⟨θ,hθ,he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos c.val.arg
  let t : ℝ := θ / (2 * Real.pi)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ.1 Real.two_pi_pos.le,(div_le_one Real.two_pi_pos).mpr hθ.2.le⟩
  have he' : Real.fourierChar t = c := by
    rw [Real.fourierChar_apply',show 2*Real.pi*t = θ by dsimp [t]; field_simp]
    exact he.symm.trans (Circle.exp_arg c)
  let r : I := ⟨‖z.val‖,hr.le,hz⟩
  let u : I := ⟨t*‖z.val‖,mul_nonneg ht.1 hr.le,by nlinarith [ht.2,mul_le_mul_of_nonneg_right ht.2 hr.le]⟩
  let x : Triangle := ⟨(r,u), by change t*‖z.val‖ ≤ ‖z.val‖; nlinarith [mul_le_mul_of_nonneg_right ht.2 hr.le]⟩
  refine ⟨x,Subtype.ext ?_⟩
  change (‖z.val‖ : ℂ) * (Real.fourierChar ((t*‖z.val‖)/‖z.val‖) : ℂ) = z.val
  rw [mul_div_cancel_right₀ _ hr.ne', he']
  change (‖z.val‖ : ℂ) * (z.val / (‖z.val‖ : ℂ)) = z.val
  field_simp [hr.ne']

def outer (t : I) : Triangle := ⟨(1,t),t.2.2⟩

theorem fold_disk :
    ∃ h : Quot seam ≃ₜ Disk,
      ∀ t : I, (h (Quot.mk seam (outer t))).val = (Real.fourierChar t : ℂ) := by
  let : CompactSpace Triangle := isCompact_iff_compactSpace.mp <|
    (isClosed_le (continuous_subtype_val.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)).isCompact
  let f : Quot seam → Disk := Quot.lift fold (fun _ _ h => fold_eq_of_seam h)
  have hi : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ h
    rcases fold_fiber h with rfl|xy|yx
    · rfl
    · exact Quot.sound xy
    · exact (Quot.sound yx).symm
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,h⟩ := fold_surjective z
    exact ⟨Quot.mk _ x,h⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  have hc : Continuous f := continuous_quot_lift _ (continuous_polar.subtype_mk _)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hc,?_⟩
  intro t
  change (1 : ℂ) * (Real.fourierChar ((t:ℝ)/1) : ℂ) = _
  simp

end
end PoincareTriangleFold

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

/-!
# Straighten the two neighboring sides of a weighted disk
Adapted from mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32.
Copyright (c) 2026 ClassificationOfSurfaces contributors. Licensed under Apache-2.0.
-/

/- ClassificationOfSurfaces.PolygonalQuotient -/
section
namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
structure PolygonCell (_n : ℕ) where
  val : ℂ
  property : val ∈ Metric.closedBall (0 : ℂ) 1
namespace PolygonCell
theorem ext {n : ℕ} {x y : PolygonCell n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp_all
noncomputable instance (n : ℕ) : TopologicalSpace (PolygonCell n) :=
  TopologicalSpace.induced val inferInstance
theorem continuous_val {n : ℕ} : Continuous (fun x : PolygonCell n => x.val) :=
  continuous_induced_dom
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
end PolygonCell
namespace PolygonGluing
universe u
namespace Side
end Side
namespace ParameterDirection
end ParameterDirection
namespace Identification
end Identification
end PolygonGluing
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
theorem radialHomeomorph_ofCircle {n m : ℕ} (h : Circle ≃ₜ Circle)
    (z : Circle) :
    radialHomeomorph h (ofCircle n z) = ofCircle m (h z) := by
  apply PolygonCell.ext
  exact Circle.radialMap_coe h z
end PolygonCell
end LeanEval.Topology.ClassificationOfSurfaces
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
instance (T : PlaneComplex) : Fintype T.Vertex := T.vertexFintype
instance (T : PlaneComplex) : DecidableEq T.Vertex := T.vertexDecidableEq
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
end PlaneComplex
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
theorem standardTriangle_univ_mem_cells :
    (Finset.univ : Finset (Fin 3)) ∈ standardTrianglePlaneComplex.cells := by
  change (Finset.univ : Finset (Fin 3)) ∈
    (Finset.univ.powerset.filter fun t : Finset (Fin 3) => t.Nonempty).filter
      fun t => t.card = 3
  decide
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
theorem standardTrianglePlaneComplex_isTriangle :
    IsTriangle standardTrianglePlaneComplex.support := by
  exact ⟨standardTriangleVertex, standardTriangleVertex_affineIndependent,
    standardTrianglePlaneComplex_support⟩
namespace IntrinsicTwoComplex
variable (K : IntrinsicTwoComplex)
end IntrinsicTwoComplex
end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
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

open Set
open LeanEval.Topology.ClassificationOfSurfaces
namespace PoincareWeightedTriangle
noncomputable section
abbrev I := Icc (0:ℝ) 1
abbrev T := {x : I × I // x.2 ≤ x.1}
abbrev D := Metric.closedBall (0:ℂ) 1
def z (t : ℝ) : D := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩

theorem region (x : Moise.Plane) :
    x ∈ TriangleCell.StandardTriangle ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  rw [TriangleCell.StandardTriangle,Moise.standardTrianglePlaneComplex_support]
  constructor
  · apply (show convexHull ℝ (range Moise.standardTriangleVertex) ⊆
        {x : Moise.Plane | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} from ?_)
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      fin_cases i <;> norm_num [Moise.standardTriangleVertex]
    · rintro x ⟨hx,hx',hxsum⟩ y ⟨hy,hy',hysum⟩ a b ha hb hab
      change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a*x 1+b*y 1 ∧
        (a*x 0+b*y 0)+(a*x 1+b*y 1) ≤ 1
      exact ⟨by positivity,by positivity,by nlinarith [mul_le_mul_of_nonneg_left hxsum ha,mul_le_mul_of_nonneg_left hysum hb]⟩
  · rintro ⟨hx,hy,hs⟩
    let w : Fin 3 → ℝ := ![1-x 0-x 1,x 0,x 1]
    apply mem_convexHull_of_exists_fintype w Moise.standardTriangleVertex
    · intro i; fin_cases i <;> simp [w] <;> linarith
    · simp [w,Fin.sum_univ_three]
      ring
    · exact fun i => mem_range_self i
    · ext j
      fin_cases j <;> simp [w,Fin.sum_univ_three,Moise.standardTriangleVertex]

def coords (x : TriangleCell.StandardTriangle) : T := by
  have h := (region x.val).mp x.2
  have hx := h.1
  have hy := h.2.1
  have hs := h.2.2
  exact ⟨(⟨1-x.val 0,by constructor <;> linarith⟩,
    ⟨1-x.val 0-x.val 1,by constructor <;> linarith⟩),by change 1-x.val 0-x.val 1 ≤ 1-x.val 0; linarith⟩

def fromCoords (x : T) : TriangleCell.StandardTriangle := by
  let r : ℝ := x.1.1
  let u : ℝ := x.1.2
  refine ⟨!₂[1-r,r-u], (region _).mpr ?_⟩
  change 0 ≤ 1-r ∧ 0 ≤ r-u ∧ (1-r)+(r-u) ≤ 1
  have hu : 0 ≤ u := x.1.2.2.1
  have hur : u ≤ r := x.2
  have hr : r ≤ 1 := x.1.1.2.2
  exact ⟨by linarith,by linarith,by linarith⟩

def affine : TriangleCell.StandardTriangle ≃ₜ T where
  toFun := coords
  invFun := fromCoords
  left_inv x := by
    apply Subtype.ext
    ext j
    fin_cases j <;> dsimp [fromCoords,coords] <;> ring
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [fromCoords,coords] <;> ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> dsimp [coords] <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [fromCoords] <;> fun_prop

def diskCell : D ≃ₜ PolygonCell 3 where
  toFun x := ⟨x.val,x.2⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := PolygonCell.continuous_val.subtype_mk _

def weights (n : ℕ) : List ℕ := [1,1,n]
theorem posW (n : ℕ) (hn : 0<n) : WeightedCircle.Positive (weights n) := by
  intro w hw
  simp [weights] at hw
  rcases hw with rfl|rfl <;> omega

def hc (n : ℕ) (hn : 0<n) := WeightedCircle.circleHomeomorph (weights n) (posW n hn) (by simp [weights])
def total (n : ℕ) (hn : 0<n) : D ≃ₜ T :=
  diskCell.trans ((PolygonCell.radialHomeomorph (n:=3) (m:=3) (hc n hn).symm).trans
    (TriangleCell.cellHomeomorph.trans affine))

theorem markWeighted (n : ℕ) (hn : 0<n) (i : Fin 3) (t : I) :
    total n hn (z ((((weights n).take i).sum + ((weights n).get i:ℝ)*(t:ℝ))/(weights n).sum)) =
    affine (TriangleCell.cellHomeomorph (PolygonCell.side i t)) := by
  let c := Circle.exp (PolygonCell.sideAngle i t)
  have hw : hc n hn c = Real.fourierChar
        ((((weights n).take i).sum + ((weights n).get i:ℝ)*(t:ℝ))/(weights n).sum) := by
    rw [hc,show c = Circle.exp (2*Real.pi/(weights n).length*((i:ℝ)+t)) by
      dsimp [c,PolygonCell.sideAngle,weights]
      congr 1
      push_cast
      ring]
    rw [WeightedCircle.circleHomeomorph_exp_index_add' (weights n) (posW n hn) (by simp [weights]) i t,Real.fourierChar_apply']
    congr 1
    ring
  have hd : diskCell (z ((((weights n).take i).sum + ((weights n).get i:ℝ)*(t:ℝ))/(weights n).sum)) =
      PolygonCell.ofCircle 3 (hc n hn c) := by
    rw [hw]
    rfl
  change affine (TriangleCell.cellHomeomorph
    (PolygonCell.radialHomeomorph (hc n hn).symm (diskCell _))) = _
  rw [hd,PolygonCell.radialHomeomorph_ofCircle,Homeomorph.symm_apply_apply]
  rfl

theorem aff_fst (x : TriangleCell.StandardTriangle) : ((affine x).val.1:ℝ) = 1-x.val 0 := rfl
theorem aff_snd (x : TriangleCell.StandardTriangle) : ((affine x).val.2:ℝ) = 1-x.val 0-x.val 1 := rfl

theorem side0 (n : ℕ) (hn : 0<n) (t : I) :
    (total n hn (z (t/((n:ℝ)+2)))).1 = (unitInterval.symm t,unitInterval.symm t) := by
  have h := congrArg Subtype.val (markWeighted n hn (0 : Fin 3) t)
  simp [weights] at h
  rw [show (n:ℝ)+2 = 1+(1+n) by ring]
  rw [h,TriangleCell.cellHomeomorph_side]
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [aff_fst,aff_snd,Moise.standardTriangleVertex,AffineMap.lineMap_apply_module,unitInterval.symm]

theorem side1 (n : ℕ) (hn : 0<n) (t : I) :
    (total n hn (z ((1+t)/((n:ℝ)+2)))).1 = (t,0) := by
  have h := congrArg Subtype.val (markWeighted n hn (1 : Fin 3) t)
  simp [weights] at h
  rw [show (n:ℝ)+2 = 1+(1+n) by ring]
  rw [h,TriangleCell.cellHomeomorph_side]
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [aff_fst,aff_snd,Moise.standardTriangleVertex,AffineMap.lineMap_apply_module]

theorem side2 (n : ℕ) (hn : 0<n) (t : I) :
    (total n hn (z ((2+(n:ℝ)*t)/((n:ℝ)+2)))).1 = (1,t) := by
  have h := congrArg Subtype.val (markWeighted n hn (2 : Fin 3) t)
  simp [weights] at h
  rw [show (n:ℝ)+2 = 1+(1+n) by ring]
  rw [h,TriangleCell.cellHomeomorph_side]
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [aff_fst,aff_snd,Moise.standardTriangleVertex,AffineMap.lineMap_apply_module]
end
end PoincareWeightedTriangle

open Set
namespace PoincareFrontCancel
noncomputable section
open PoincareWeightedTriangle
abbrev Word := List (ℕ × Bool)
def S (x y : T) := (x.val.1:ℝ) = y.val.1 ∧ (x.val.2:ℝ) = 0 ∧ (y.val.2:ℝ) = y.val.1
def base (t : I) := Quot.mk S (⟨(1,t),t.2.2⟩ : T)
def g (t : ℝ) := base (projIcc 0 1 zero_le_one t)
def pos {w : Word} (i : Fin w.length) (t : ℝ) := ((i:ℝ)+t)/w.length
def turn (a b : ℕ × Bool) (t : I) : I := if a.2=b.2 then t else unitInterval.symm t
def R {X : Type} (q : ℝ → X) (w : Word) (x y : X) :=
  ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
  ∃ t : I, x = q (pos i t) ∧ y = q (pos j (turn (w.get i) (w.get j) t))
def RawR {X : Type} (q : ℝ → X) (w : Word) (x y : X) :=
  ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
  ∃ t : I, x = q ((i+t)/w.length) ∧
    y = q ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length)
theorem R_iff {X : Type} (q : ℝ → X) (w : Word) (x y : X) : R q w x y ↔ RawR q w x y := by
  simp only [R,RawR,pos,turn,apply_ite,unitInterval.coe_symm_eq]

theorem pos_mem {w : Word} (i : Fin w.length) (t : I) : pos i t ∈ I := by
  have hi : (i:ℝ)+1 ≤ w.length := by exact_mod_cast i.isLt
  have hp : (0:ℝ) < w.length := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) i.isLt
  exact ⟨div_nonneg (by positivity [t.2.1]) hp.le,(div_le_one hp).mpr (by linarith [t.2.2])⟩

abbrev front (s : Word) (a : ℕ) (b : Bool) := (a,b)::(a,!b)::s
abbrev z0 (s : Word) (a : ℕ) (b : Bool) : Fin (front s a b).length := 0
abbrev z1 (s : Word) (a : ℕ) (b : Bool) : Fin (front s a b).length := (0 : Fin (s.length+1)).succ
abbrev zz (s : Word) (a : ℕ) (b : Bool) (i : Fin s.length) : Fin (front s a b).length := i.succ.succ

theorem casesIx {s : Word} {a : ℕ} {b : Bool} (i : Fin (front s a b).length) :
    i=z0 s a b ∨ i=z1 s a b ∨ ∃ k : Fin s.length, i=zz s a b k := by
  refine Fin.cases (Or.inl rfl) ?_ i
  intro j
  refine Fin.cases (Or.inr (Or.inl rfl)) ?_ j
  exact fun k => Or.inr (Or.inr ⟨k,rfl⟩)

theorem fresh {s : Word} {a : ℕ} {b : Bool}
    (h : ∀ a', ((front s a b).filter (fun k => k.1==a')).length ≤ 2) (i : Fin s.length) :
    (s.get i).1 ≠ a := by
  intro eq
  have hm : s.get i ∈ s.filter (fun k => k.1==a) := List.mem_filter.mpr ⟨List.get_mem _ _, beq_iff_eq.mpr eq⟩
  have hn := List.length_pos_of_mem hm
  have := h a
  simp only [front,List.filter_cons,beq_self_eq_true,if_true,List.length_cons] at this
  omega

theorem tailMark {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) (i : Fin s.length) (t : I) :
    Quot.mk S (total s.length hn (z (pos (zz s a b i) t))) = g (pos i t) := by
  let u : I := ⟨pos i t,pos_mem i t⟩
  have eq : pos (zz s a b i) t = (2+(s.length:ℝ)*u)/((s.length:ℝ)+2) := by
    have hp : (s.length:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [pos,u,zz,front]
    push_cast
    field_simp
    <;> ring
  unfold g
  rw [projIcc_of_mem zero_le_one (pos_mem i t),eq]
  congr 1
  apply Subtype.ext
  exact side2 s.length hn u

theorem mark0 {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) (t : I) :
    (total s.length hn (z (pos (z0 s a b) t))).val = (unitInterval.symm t,unitInterval.symm t) := by
  convert side0 s.length hn t using 4 <;> simp [pos,z0,front] <;> ring
theorem mark1 {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) (t : I) :
    (total s.length hn (z (pos (z1 s a b) t))).val = (t,0) := by
  convert side1 s.length hn t using 4 <;> simp [pos,z1,front] <;> ring

theorem pair_eq {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) (t : I) :
    Quot.mk S (total s.length hn (z (pos (z1 s a b) t))) =
    Quot.mk S (total s.length hn (z (pos (z0 s a b) (unitInterval.symm t)))) := by
  apply Quot.sound
  unfold S
  rw [mark1,mark0,unitInterval.symm_symm]
  exact ⟨rfl,rfl,rfl⟩

theorem map_rel {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length)
    (cap : ∀ a', ((front s a b).filter (fun k => k.1==a')).length ≤ 2) {x y : D} (h : R z (front s a b) x y) :
    Quot.mk (R g s) (Quot.mk S (total s.length hn x)) = Quot.mk (R g s) (Quot.mk S (total s.length hn y)) := by
  obtain ⟨i,j,hd,hl,t,rfl,rfl⟩ := h
  rcases casesIx i with rfl|rfl|⟨i,rfl⟩ <;> rcases casesIx j with rfl|rfl|⟨j,rfl⟩
  · exact (hd rfl).elim
  · have ht : turn (a,b) (a,!b) t = unitInterval.symm t := by cases b <;> rfl
    change _ = Quot.mk _ (Quot.mk _ (total s.length hn (z (pos (z1 s a b) (turn (a,b) (a,!b) t)))))
    rw [ht, pair_eq hn (unitInterval.symm t),unitInterval.symm_symm]
  · exact (fresh cap j hl.symm).elim
  · have ht : turn (a,!b) (a,b) t = unitInterval.symm t := by cases b <;> rfl
    change _ = Quot.mk _ (Quot.mk _ (total s.length hn (z (pos (z0 s a b) (turn (a,!b) (a,b) t)))))
    rw [ht,pair_eq hn t]
  · exact (hd rfl).elim
  · exact (fresh cap j hl.symm).elim
  · exact (fresh cap i hl).elim
  · exact (fresh cap i hl).elim
  · rw [tailMark hn i,tailMark hn j]
    exact Quot.sound ⟨i,j,fun h => hd (congrArg (zz s a b) h),hl,t,rfl,rfl⟩

theorem inv_seam {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) {x y : T} (h : S x y) :
    Quot.mk (R z (front s a b)) ((total s.length hn).symm x) =
      Quot.mk (R z (front s a b)) ((total s.length hn).symm y) := by
  obtain ⟨hr,hx,hy⟩ := h
  let t := x.val.1
  have Hx : total s.length hn (z (pos (z1 s a b) t)) = x := by
    apply Subtype.ext
    rw [mark1]
    exact Prod.ext rfl (Subtype.ext hx.symm)
  have Hy : total s.length hn (z (pos (z0 s a b) (unitInterval.symm t))) = y := by
    apply Subtype.ext
    rw [mark0,unitInterval.symm_symm]
    exact Prod.ext (Subtype.ext hr) (Subtype.ext (hr.trans hy.symm))
  rw [← Hx,← Hy,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  apply Quot.sound
  refine ⟨z1 s a b,z0 s a b,by simp [z0,z1],rfl,t,rfl,?_⟩
  cases b <;> rfl

def k {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) : Quot S → Quot (R z (front s a b)) :=
  Quot.lift (fun p => Quot.mk _ ((total s.length hn).symm p)) (fun _ _ h => inv_seam hn h)

theorem k_tail {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) (i : Fin s.length) (t : I) :
    k (a:=a) (b:=b) hn (g (pos i t)) = Quot.mk (R z (front s a b)) (z (pos (zz s a b i) t)) := by
  rw [← tailMark (a:=a) (b:=b) hn i t]
  simp only [k,Homeomorph.symm_apply_apply]

theorem k_rel {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length) {x y : Quot S} (h : R g s x y) :
    k (a:=a) (b:=b) hn x = k hn y := by
  obtain ⟨i,j,hd,hl,t,rfl,rfl⟩ := h
  rw [k_tail,k_tail]
  exact Quot.sound ⟨zz s a b i,zz s a b j,fun eq => hd (Fin.succ_injective _ (Fin.succ_injective _ eq)),hl,t,rfl,rfl⟩

def homeo {s : Word} {a : ℕ} {b : Bool} (hn : 0<s.length)
    (cap : ∀ a', ((front s a b).filter (fun k => k.1==a')).length ≤ 2) :
    Quot (R z (front s a b)) ≃ₜ Quot (R g s) where
  toFun := Quot.lift (fun x => Quot.mk _ (Quot.mk S (total s.length hn x))) (fun _ _ h => map_rel hn cap h)
  invFun := Quot.lift (k hn) (fun _ _ h => k_rel hn h)
  left_inv := by
    rintro ⟨x⟩
    change Quot.mk _ ((total s.length hn).symm (total s.length hn x)) = _
    rw [Homeomorph.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨x⟩⟩
    change Quot.mk _ (Quot.mk S ((total s.length hn) ((total s.length hn).symm x))) = _
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_quot_mk.comp (total s.length hn).continuous))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_lift _ (continuous_quot_mk.comp (total s.length hn).symm.continuous))

theorem front_cancel (s : Word) (a : ℕ) (b : Bool) (hs : s ≠ [])
    (cap : ∀ a', ((front s a b).filter (fun k => k.1==a')).length ≤ 2) :
    ∃ v : Word, v.length < (front s a b).length ∧ v ≠ [] ∧
      (∀ a', (v.filter (fun k => k.1==a')).length ≤ 2) ∧
      Nonempty (Quot (RawR z (front s a b)) ≃ₜ Quot (RawR g v)) := by
  refine ⟨s,by simp [front],hs,?_,?_⟩
  · intro a'
    have sub : s.Sublist (front s a b) := ((List.Sublist.refl s).cons _).cons _
    exact (sub.filter _).length_le.trans (cap a')
  · exact ⟨(Homeomorph.Quot.congrRight (fun x y => (R_iff z _ x y).symm)).trans
      ((homeo (List.length_pos_of_ne_nil hs) cap).trans (Homeomorph.Quot.congrRight (R_iff g _)))⟩
end
end PoincareFrontCancel

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1.H2 :=
  PoincareCancelFolding.main PoincareTriangleFold.fold_disk
    (PoincareCancelRotation.main PoincareWordRotation.rotate_word PoincareFrontCancel.front_cancel)
