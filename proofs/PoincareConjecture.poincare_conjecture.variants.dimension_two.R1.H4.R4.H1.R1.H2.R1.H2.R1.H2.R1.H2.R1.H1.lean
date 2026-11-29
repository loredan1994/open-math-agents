import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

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

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  PoincareWordRotation.rotate_word
