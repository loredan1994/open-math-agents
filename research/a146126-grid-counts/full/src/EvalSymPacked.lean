import EvalSymmetry
import EvalHistogram
import PackedWindow

namespace GridSymmetry
open GridEval

/-- The histogram weights as nine bounded natural coordinates. -/
def vec (k : Nat) : Vec := fun i => digit k i
def key (x : Vec) : Nat := GridPacked.encode 9 x
def vecTerm (t : Term) : Vec × Int := (vec t.1,t.2)

theorem digits_encode {x : Vec} (h : ∀ i,x i<16) : vec (key x) = x := by
  funext j
  exact GridPacked.encode_digit _ _ h j

theorem encode_vec {k : Nat} (h : k < 16^9) : key (vec k) = k := GridPacked.encode_digits _ _ h

theorem key_small {x : Vec} (h : ∀ i, x i < 16) : key x < 16^9 := by
  have bound := GridPacked.encode_mono (g:=fun _ : Fin 9 => 15) (fun i => Nat.le_of_lt_succ (h i))
  exact lt_of_le_of_lt bound (by decide +kernel)

theorem valid_key {x : Vec} (h : valid x) : digitValid (key x) = true := by
  have h16 (i : Fin 9) : x i < 16 := by have := h i; omega
  simp only [digitValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  refine ⟨key_small h16,fun j hj => ?_⟩
  have e := congrFun (digits_encode h16) (⟨j,hj⟩ : Fin 9)
  change digit (key x) j = _ at e
  exact e ▸ h ⟨j,hj⟩

theorem fit_iff {x y : Vec} (hx : valid x) (hy : valid y) :
    fits (key x) (key y) = true ↔ x ≤ y := by
  change decide (((GridPacked.encode 9 y ||| 0x888888888) - GridPacked.encode 9 x) &&& 0x888888888 = 0x888888888) = true ↔ _
  rw [decide_eq_true_eq]
  exact GridPacked.guard 9 x y (fun i => (hx i).trans_lt (by decide)) (fun i => (hy i).trans_lt (by decide))

theorem sum_packed (hist : List Term) (V : Nat → Int) (s : Vec) (hs : valid s) (i : Fin 9)
    (hg : ∀ t∈hist, t.1 <16^9 ∧ valid (vec t.1)) :
    ((termList hist (key s) i).map fun t => t.2 * V t.1).sum =
    ((hist.map vecTerm).map (term (fun s => V (key s)) s i)).sum := by
  induction hist with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ek,ev⟩ := hg e (by simp)
    have ef : fits e.1 (key s) = true ↔ vec e.1 ≤ s := by
      simpa only [encode_vec ek] using (fit_iff ev hs)
    have tail := ih (fun t ht => hg t (by simp [ht]))
    change ((List.filterMap _ (e::es)).map _).sum = _
    simp only [List.filterMap_cons,List.map_cons,List.sum_cons]
    by_cases bound : vec e.1 ≤ s
    · have fit := ef.mpr bound
      have sub := GridPacked.encode_sub (k:=9) bound
      change key (s-vec e.1) = key s - key (vec e.1) at sub
      rw [encode_vec ek] at sub
      by_cases z : digit e.1 i=0
      · simp only [fit,z,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,if_false]
        rw [←tail]
        simp [term,vecTerm,bound,show vec e.1 i = 0 from z,termList]
      · simp only [fit,bne_iff_ne,z,not_false_eq_true,decide_true,Bool.and_true,if_true]
        simp [term,vecTerm,bound,vec,←sub,←tail,termList,z,fit]
          <;> simpa [termList,List.map_map] using tail
    · have noFit := Bool.eq_false_iff.mpr (fun h => bound (ef.mp h))
      simp only [noFit,Bool.false_and,Bool.false_eq_true,if_false]
      rw [←tail]
      simp [term,vecTerm,bound,termList]

theorem packed_at (hist : List Term) (V : Nat → Int) (ok : satisfies (histProblem hist) V)
    (s i : Nat) (hi : i<9) (hs : digitValid s = true) (di : 0 < digit s i) :
    (2*(digit s i : Int))*V s = ((termList hist s i).map fun t => t.2 * V t.1).sum := by
  have d : (histProblem hist).divisor s i = 2*digit s i := if_pos hi
  have dpos : 0 < (histProblem hist).divisor s i := d.symm ▸ Nat.mul_pos (by decide) di
  have eq := ok.2 s i hs dpos
  rw [d,Nat.cast_mul,Nat.cast_ofNat] at eq
  exact eq

theorem obeys_of_packed (hist : List Term) (V : Nat → Int)
    (ok : satisfies (histProblem hist) V)
    (hg : ∀ t∈hist, t.1 <16^9 ∧ valid (vec t.1)) :
    obeys (hist.map vecTerm) (fun s => V (key s)) := by
  constructor
  · exact ok.1
  · intro s hs i hi
    have h16 (j : Fin 9) : s j < 16 := (hs j).trans_lt (by decide)
    have di : digit (key s) i = s i := congrFun (digits_encode h16) i
    have ge : 0 < digit (key s) i := di.symm ▸ Nat.pos_of_ne_zero hi
    have eq := packed_at hist V ok (key s) i i.isLt (valid_key (x:=s) hs) ge
    rw [di] at eq
    exact eq.trans (sum_packed hist V s hs i hg)

end GridSymmetry
