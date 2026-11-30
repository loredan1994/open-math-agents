import EvalData
import PackedWindow
import Mathlib.LinearAlgebra.Matrix.Notation

namespace GridD4
open GridEval

def src : Fin 8 → Fin 9 → Fin 9 := ![![0,1,2,3,4,5,6,7,8],![0,3,6,1,4,7,2,5,8],![6,7,8,3,4,5,0,1,2],![2,5,8,1,4,7,0,3,6],![2,1,0,5,4,3,8,7,6],![6,3,0,7,4,1,8,5,2],![8,7,6,5,4,3,2,1,0],![8,5,2,7,4,1,6,3,0]]
def inverse : Fin 8 → Fin 8 := ![0,1,2,5,4,3,6,7]
def perm (g : Fin 8) : Equiv.Perm (Fin 9) where
  toFun := src g
  invFun := src (inverse g)
  left_inv := (by decide +kernel : ∀ a j, src (inverse a) (src a j) = j) g
  right_inv := (by decide +kernel : ∀ a j, src a (src (inverse a) j) = j) g

private theorem bound_and (x m : Nat) (h : m<2^36) : x &&& m < 2^36 :=
  lt_of_le_of_lt Nat.and_le_right h
private theorem bound_left (x m k : Nat) (h : m <<< k < 2^36) : (x &&& m) <<< k < 2^36 := by
  simpa only [Nat.shiftLeft_eq] using lt_of_le_of_lt (Nat.mul_le_mul_right (2^k) (Nat.and_le_right (n:=x) (m:=m))) (by simpa only [Nat.shiftLeft_eq] using h : m*2^k<2^36)
private theorem bound_right (x m k : Nat) (h : m >>> k < 2^36) : (x &&& m) >>> k < 2^36 := by
  simpa only [Nat.shiftRight_eq_div_pow] using lt_of_le_of_lt (Nat.div_le_div_right (c:=2^k) (Nat.and_le_right (n:=x) (m:=m))) (by simpa only [Nat.shiftRight_eq_div_pow] using h : m/2^k<2^36)

set_option maxHeartbeats 2000000 in
theorem high (g s : Nat) : GridCRTData.orient g s < 2^36 := by
  unfold GridCRTData.orient
  have hg := Nat.mod_lt g (by decide : 0 < 8)
  generalize g%8=r at *
  interval_cases r
  · exact (bound_and s 0xfffffffff (by decide))
  · exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound_and s 0xf000f000f (by decide)) (bound_left s 0xf000f0 8 (by decide))) (bound_left s 0xf00 16 (by decide))) (bound_right s 0xf000f000 8 (by decide))) (bound_right s 0xf000000 16 (by decide)))
  · exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound_left s 0xfff 24 (by decide)) (bound_and s 0xfff000 (by decide))) (bound_right s 0xfff000000 24 (by decide)))
  · exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound_left s 0xf 24 (by decide)) (bound_left s 0xf0000f0 8 (by decide))) (bound_right s 0xf0000f00 8 (by decide))) (bound_left s 0xf000 16 (by decide))) (bound_and s 0xf0000 (by decide))) (bound_right s 0xf00000 16 (by decide))) (bound_right s 0xf00000000 24 (by decide)))
  · exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound_left s 0xf00f00f 8 (by decide)) (bound_and s 0xf00f00f0 (by decide))) (bound_right s 0xf00f00f00 8 (by decide)))
  · exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound_left s 0xf0000f 8 (by decide)) (bound_left s 0xf0 16 (by decide))) (bound_left s 0xf00 24 (by decide))) (bound_right s 0xf0000f000 8 (by decide))) (bound_and s 0xf0000 (by decide))) (bound_right s 0xf000000 24 (by decide))) (bound_right s 0xf0000000 16 (by decide)))
  · exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound_left s 0xf 32 (by decide)) (bound_left s 0xf0 24 (by decide))) (bound_left s 0xf00 16 (by decide))) (bound_left s 0xf000 8 (by decide))) (bound_and s 0xf0000 (by decide))) (bound_right s 0xf00000 8 (by decide))) (bound_right s 0xf000000 16 (by decide))) (bound_right s 0xf0000000 24 (by decide))) (bound_right s 0xf00000000 32 (by decide)))
  · exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (bound_left s 0xf 32 (by decide)) (bound_left s 0xf0f0 16 (by decide))) (bound_and s 0xf0f0f00 (by decide))) (bound_right s 0xf0f00000 16 (by decide))) (bound_right s 0xf00000000 32 (by decide)))

-- Each low payload bit has the source designated by the coordinate permutation.
set_option maxHeartbeats 8000000 in
theorem low (g : Fin 8) (j : Fin 9) (b : Fin 4) (s : Nat) :
    (GridCRTData.orient g s).testBit (4*j.val+b.val) = s.testBit (4*(src g j).val+b.val) := by
  fin_cases g <;> fin_cases j <;> fin_cases b <;>
    norm_num [GridCRTData.orient,src,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft] <;>
    simp +ground

theorem digit_orient (g : Fin 8) (j : Fin 9) (s : Nat) :
    digit (GridCRTData.orient g s) j = digit s (src g j) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (((GridCRTData.orient g s >>> (4*j.val)) % 2^4).testBit k) =
      (((s >>> (4*(src g j).val)) % 2^4).testBit k)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases hk : k<4
  · simp only [hk,decide_true,Bool.true_and]
    exact low g j ⟨k,hk⟩ s
  · simp [hk]

#print axioms digit_orient
end GridD4
