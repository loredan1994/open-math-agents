import EvalInvariant
import EvalRowsDone
import Mathlib.RingTheory.Coprime.Lemmas

namespace GridCRTData
open GridEval

private theorem in_axis {s i : Nat} (h : 0<prob.divisor s i) : i<9 := by
  change 0<(if i<9 then 2*digit s i else 0) at h
  split at h
  · assumption
  · omega

theorem cancellation (w : Fin 6) (s i : Nat) (hs : prob.valid s = true) (hd : 0 < prob.divisor s i) :
    IsCoprime (widthMod w) (prob.divisor s i : Int) := by
  have hi := in_axis hd
  have eq : prob.divisor s i = 2*digit s i := if_pos hi
  have hb := (valid_state.mp hs).2 (⟨i,hi⟩ : Fin 9)
  change digit s i ≤ 5 at hb
  have pos : 0 < digit s i := by rw [eq] at hd; omega
  let k : Fin 5 := ⟨digit s i-1,by omega⟩
  have di : k.val+1=digit s i := by dsimp [k]; omega
  have small : ∀ (w : Fin 6) (k : Fin 5), Int.gcd (widthMod w) ((2*(k.val+1):Nat):Int) = 1 :=
    by decide +kernel
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  rw [eq,←di]
  exact small w k

theorem packed_mod (w : Fin 6) (V : Nat → Int)
    (hv : satisfies (histProblem (scalarHist (scalarClass w))) V) : modSatisfies (widthMod w) prob V := by
  apply class_modSatisfies hKeys hIds masks 1296 hVal (scalarClass w) (widthMod w) V hv
  · exact fun j hj => masks_match ⟨j,hj⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have ok := (tag_bounds ⟨j,List.mem_range.mp hj⟩).1
    exact (class_residue w ⟨_,ok⟩).symm
  · exact fun _ hs _ ht => fits_state hs (hist_valid _ ht)

theorem final_of_invariant (w : Fin 6) (V : Nat → Int)
    (hv : satisfies (histProblem (scalarHist (scalarClass w))) V)
    (symm : ∀ (g : Nat) (s : Nat), digitValid s = true → V (orient g s) = V s)
    (lo : 0 ≤ V 0x555555555) (upper : V 0x555555555 ≤ 2^324) : V 0x555555555 = expected w := by
  have h := crt_sound (Int.dvd_of_emod_eq_zero (modulus_dvd w)) (packed_mod w V hv) (cancellation w)
    table hint orient (fun _ _ hs hd _ ht g => symm g _ (residual_valid hs (in_axis hd) ht))
    9604 EvalAllSix.all_rows 9603 (by decide)
  rw [final_key] at h
  have res := h.symm.trans (final_value w)
  change _ % _ = _ % _ at res
  have small : ∀ j, 0 ≤ expected j ∧ expected j ≤ 2^324 := by decide +kernel
  rw [Int.emod_eq_of_lt lo (upper.trans_lt (modulus_large w)),
      Int.emod_eq_of_lt (small w).1 ((small w).2.trans_lt (modulus_large w))] at res
  exact res

#print axioms final_of_invariant
end GridCRTData
