import EvalOrbitData
import EvalSymPacked
import EvalManifest
import EvalProjection
import EvalResidues

namespace GridCRTData
open GridSymmetry GridEval

def scalarHist (f : Nat → Int) := (classArray hKeys hIds 1296 f).toList

theorem valid_state {s : Nat} : digitValid s = true ↔ s<16^9 ∧ valid (vec s) := by
  simp only [digitValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact and_congr_right (fun _ => ⟨fun h j => h j j.isLt,fun h j hj => h ⟨j,hj⟩⟩)

theorem hist_valid (f : Nat → Int) {t} (ht : t∈scalarHist f) : t.1<16^9 ∧ valid (vec t.1) := by
  change t∈(classArray hKeys hIds 1296 f).toList at ht
  rw [←tagged_array] at ht
  simp only [weights,tagged,List.map_map,List.mem_map,List.mem_range,Function.comp_apply] at ht
  obtain ⟨k,hk,rfl⟩ := ht
  exact valid_state.mp (tag_bounds ⟨k,hk⟩).2

theorem fits_state {s k : Nat} (hs : digitValid s = true) (hk : k<16^9 ∧ valid (vec k)) :
    fits k s = true ↔ ∀ j<9, digit k j ≤ digit s j := by
  obtain ⟨sk,vs⟩ := valid_state.mp hs
  have eq := fit_iff hk.2 vs
  rw [encode_vec hk.1,encode_vec sk] at eq
  exact eq.trans ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.isLt⟩

theorem sub_valid {s k : Nat} (hs : digitValid s=true) (hk : k<16^9 ∧ valid (vec k))
    (fit : fits k s = true) : digitValid (s-k)=true := by
  obtain ⟨sk,vs⟩ := valid_state.mp hs
  have le : vec k ≤ vec s := fun j => (fits_state hs hk).mp fit j j.isLt
  have eq := GridPacked.encode_sub (k:=9) le
  change key (vec s - vec k) = key (vec s) - key (vec k) at eq
  rw [encode_vec hk.1,encode_vec sk] at eq
  rw [←eq]
  exact valid_key (fun j => (Nat.sub_le ..).trans (vs j))

theorem residual_valid {s i : Nat} (hs : digitValid s=true) (hi : i<9)
    {t : Term} (ht : t ∈ classTermList hKeys hIds masks 1296 hVal s i) :
    digitValid t.1 = true := by
  have pm := class_perm (f:=hVal) (fun j hj => masks_match ⟨j,hj⟩) hi
    (fun k hk => (valid_state.mp hs).2 ⟨k,hk⟩)
    (fun e he => fits_state hs (hist_valid hVal he))
  have hmem := pm.mem_iff.mp ht
  obtain ⟨e,he,ok⟩ := List.mem_filterMap.mp hmem
  split at ok
  next h =>
    cases ok
    exact sub_valid hs (hist_valid hVal he) (Bool.and_eq_true_iff.mp h).1
  next => cases ok

def histPerm (g : Fin 8) : Equiv.Perm (Fin 1296) where
  toFun := GridOrbitData.move g
  invFun := GridOrbitData.move (GridOrbitData.inv g)
  left_inv := fun j => (GridOrbitData.valid g j).2.2.1
  right_inv := fun j => (GridOrbitData.valid g j).2.2.2

theorem scalar_sym (f : Nat → Int) (g : Fin 8) (p : Equiv.Perm (Fin 9))
    (digs : ∀ (j : Fin 9) s, digit (orient g s) j = digit s (p j)) :
    (((scalarHist f).map vecTerm).map (rotTerm p)).Perm ((scalarHist f).map vecTerm) := by
  let F (j : Fin 1296) : Vec × Int := (vec (lane hKeys 36 j),f (lane hIds 6 j))
  have maps : (scalarHist f).map vecTerm = List.ofFn F := by
    simp only [scalarHist,classArray,Array.toList_ofFn,List.map_ofFn]; rfl
  rw [maps,List.map_ofFn]
  have eq : rotTerm p ∘ F = F ∘ histPerm g := by
    funext j
    obtain ⟨k,id,_⟩ := GridOrbitData.valid g j
    apply Prod.ext
    · funext i
      change digit (lane hKeys 36 j) (p i) = digit (lane hKeys 36 (GridOrbitData.move g j)) i
      rw [k,digs]
    · change f (lane hIds 6 j) = f (lane hIds 6 (GridOrbitData.move g j))
      rw [id]
  rw [eq]
  exact (histPerm g).ofFn_comp_perm F

theorem orient_invariant (f : Nat → Int) (V : Nat → Int) (hv : satisfies (histProblem (scalarHist f)) V)
    (g : Fin 8) (p : Equiv.Perm (Fin 9)) (high : ∀ s, orient g s < 16^9)
    (digs : ∀ (j : Fin 9) s, digit (orient g s) j = digit s (p j)) {s : Nat} (hs : digitValid s=true) :
    V (orient g s) = V s := by
  have good := valid_state.mp hs
  have rot_eq : rot p (vec s) = vec (orient g s) := funext (fun j => (digs j s).symm)
  have eq := invariant p ((scalarHist f).map vecTerm) (scalar_sym f g p digs)
    (obeys_of_packed _ _ hv (fun _ h => hist_valid _ h)) (vec s) good.2
  simpa only [rot_eq,encode_vec (high s),encode_vec good.1] using eq

#print axioms orient_invariant
end GridCRTData
