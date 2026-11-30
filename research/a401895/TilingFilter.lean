import Mathlib

/-! An exact prefix tiling has a prescribed residual product at both ends. The two
18-digit prefixes come from yantisj2's #116127. This filter uses *both* sides of
its residual leading product inequality and the reversed trailing congruence. -/
namespace ReversalSixes

structure Seed where
  x : ℕ
  y : ℕ
  lowX : ℕ
  lowY : ℕ
  precision : ℕ := 18
  deriving DecidableEq, Repr

private def seed₁ : Seed := ⟨777000000000000000, 858000858000858000, 777, 858000858000858,18⟩
private def seed₂ : Seed := ⟨777000000000777000, 858000858000000000, 777000000000777, 858000858,18⟩

structure Ends where
  x : ℕ
  y : ℕ
  revX : ℕ
  revY : ℕ
  deriving DecidableEq, Repr

private def empty : Ends := ⟨0, 0, 0, 0⟩

def appendDigits (e : Ends) (scale i j : ℕ) : Ends :=
  ⟨10*e.x+i, 10*e.y+j, e.revX+scale*i, e.revY+scale*j⟩

def fits (s : Seed) (m : ℕ) (e : Ends) : Bool :=
  decide (3*(s.y*e.x+s.x*e.y) ≤ 2*m*10^s.precision ∧
    2*m*10^s.precision ≤ 3*((s.y+1)*(e.x+1)+(s.x+1)*(e.y+1))+5*m ∧
    (2+3*(s.lowY*e.revX+s.lowX*e.revY)) % m = 0)

private def children (s : Seed) (scale : ℕ) (e : Ends) : List Ends :=
  ((List.range 10).flatMap fun i => (List.range 10).map fun j =>
    appendDigits e scale i j).filter (fits s (10*scale))

private def frontier (s : Seed) : ℕ → List Ends
  | 0 => [empty]
  | k+1 => (frontier s k).flatMap (children s (10^k))

/-- Every digit extension satisfying the exact prefix tests appears in the list. -/
inductive Admissible (s : Seed) : ℕ → Ends → Prop
  | start : Admissible s 0 ⟨0,0,0,0⟩
  | extend {k e i j} : Admissible s k e → i<10 → j<10 →
      fits s (10*10^k) (appendDigits e (10^k) i j) = true →
      Admissible s (k+1) (appendDigits e (10^k) i j)

private theorem mem_frontier {s k e} (h : Admissible s k e) : e ∈ frontier s k := by
  induction h with
  | start => simp [frontier, empty]
  | extend h hi hj fits_eq ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_, ih, List.mem_filter.mpr ⟨?_, fits_eq⟩⟩
    apply List.mem_flatMap.mpr
    exact ⟨_,List.mem_range.mpr hi,List.mem_map.mpr ⟨_,List.mem_range.mpr hj,rfl⟩⟩

private def leadingPair (width : ℕ) (e : Ends) := (e.x / 10^(width-6),e.y / 10^(width-6))

def firstSeed : Seed := seed₁
def secondSeed : Seed := seed₂

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem firstCert : (frontier seed₁ 14).all (fun e =>
    decide (leadingPair 14 e ∈ ([(0,858000),(777000,0),(774573,2679)] : List (ℕ × ℕ)))) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem secondCert : (frontier seed₂ 6).all (fun e =>
    decide (leadingPair 6 e ∈ ([(0,858000),(777000,0),(774573,2679),(4576,852947)] : List (ℕ × ℕ)))) = true := by decide +kernel

theorem first_seed_blocks {e : Ends} (h : Admissible firstSeed 14 e) :
    (e.x/10^8,e.y/10^8) ∈ ([(0,858000),(777000,0),(774573,2679)] : List (ℕ × ℕ)) :=
  of_decide_eq_true (List.all_eq_true.mp firstCert e (mem_frontier h))

theorem second_seed_blocks {e : Ends} (h : Admissible secondSeed 6 e) :
    (e.x,e.y) ∈ ([(0,858000),(777000,0),(774573,2679),(4576,852947)] : List (ℕ × ℕ)) := by
  simpa [leadingPair] using of_decide_eq_true (List.all_eq_true.mp secondCert e (mem_frontier h))

#print axioms first_seed_blocks
#print axioms second_seed_blocks
end ReversalSixes
