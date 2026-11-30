import Records
import Left
namespace Vincular
open OMA.S_mo_290487

def suffixMinAt (w : Word) (i : ℕ) : Bool :=
  (positions w).all fun j => j ≤ i || entry w i < entry w j

private theorem positions_cons (a : ℕ) (w : Word) :
    positions (a::w) = 0 :: (positions w).map (·+1) := by simp [positions,List.range_succ_eq_map]

theorem suffixMinAt_zero (a : ℕ) (w : Word) :
    suffixMinAt (a::w) 0 = decide (∀ y∈w, a<y) := by
  apply Bool.eq_iff_iff.mpr
  rw [suffixMinAt,positions_cons]
  simp only [List.all_cons,List.all_map,Function.comp_apply, Nat.le_refl,decide_true,
    Bool.true_or,Bool.true_and,List.all_eq_true, Nat.not_succ_le_zero,
    decide_false,Bool.false_or,decide_eq_true_eq]
  constructor
  · intro h y hy
    rw [← entries_map w] at hy
    rcases List.mem_map.mp hy with ⟨k,hk,rfl⟩
    simpa [entry] using h k hk
  · intro h k hk
    have mem : entry w k ∈ w := by
      have hk' : k < w.length := List.mem_range.mp hk
      simpa [entry,hk'] using (List.getElem_mem (l:=w) (n:=k) hk')
    simpa [entry] using h _ mem

theorem suffixMinAt_cons (a : ℕ) (w : Word) (i : ℕ) :
    suffixMinAt (a::w) (i+1) = suffixMinAt w i := by
  simp [suffixMinAt,positions_cons,List.all_map, Function.comp_def,entry] <;> rfl

theorem right_count_exact (w : Word) :
    rightRecords (fun a b => a<b) w = suffixRecords w := by
  change ((positions w).filter (suffixMinAt w)).length = _
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [positions_cons, List.filter_cons, List.filter_map]
    simp only [Function.comp_def, suffixMinAt_cons, suffixMinAt_zero, suffixRecords]
    split_ifs <;> simp_all [Nat.add_comm]

#print axioms right_count_exact
end Vincular
