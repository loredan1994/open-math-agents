import Dict5
namespace Reachable.Natural.Cert
open OMA.S_oeis_a288760

theorem mem_mask (l : List ℕ) (j : ℕ) : (mask l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons i l ih =>
    simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    grind

structure Row where
  inputs : List Frac
  ids : List ℕ
  bits : ℕ
  correct : (rect inputs table4).toList = ids.map readFrac
  bitmap : mask ids = bits

def total : List Row → ℕ
  | [] => 0
  | r :: rs => r.bits ||| total rs

theorem mem_total (rows : List Row) (j : ℕ) : (total rows).testBit j = true ↔
    ∃ r ∈ rows, j ∈ r.ids := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih => simp [total,← r.bitmap,mem_mask,ih]

theorem fifth_set (rows : List Row) (size : ℕ)
    (hx : (rows.flatMap Row.inputs).toFinset = table4.toFinset)
    (bits : total rows = 2^size-1) :
    Reps ((List.range size).map readFrac) (S 5) := by
  have hblock : ∀ x, x ∈ table4 ↔ ∃ xs ∈ rows.map Row.inputs, x ∈ xs := by
    intro x
    have he := Finset.ext_iff.mp hx x
    simpa [List.mem_flatMap] using he.symm
  have hnext := rows_exact hblock
  have hd := reps_next reps4 (by decide +kernel)
  intro q
  rw [← hd q]
  constructor
  · rintro ⟨_, hw, hq⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    have hm : (total rows).testBit j = true := by simpa [bits] using (List.mem_range.mp hj)
    obtain ⟨r,hr,hi⟩ := (mem_total rows j).mp hm
    refine ⟨readFrac j,?_,hq⟩
    rw [← List.mem_toFinset, hnext]
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨r.inputs,List.mem_map.mpr ⟨r,hr,rfl⟩,r.correct ▸ List.mem_map_of_mem hi⟩
  · rintro ⟨w,hw,hq⟩
    have hw' := List.mem_toFinset.mpr hw
    rw [hnext] at hw'
    obtain ⟨xs,hxs,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw')
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxs
    rw [r.correct] at hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have hbit := (mem_total rows j).mpr ⟨r,hr,hj⟩
    have bound : j < size := by simpa [bits] using hbit
    exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr bound),hq⟩
end Reachable.Natural.Cert
#print axioms Reachable.Natural.Cert.fifth_set
