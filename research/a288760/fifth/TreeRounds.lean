import OMAStatements.S_oeis_a288760
import Std.Data.TreeSet.Lemmas

namespace Reachable
open OMA.S_oeis_a288760

def outputs (xs : List ℚ) : List ℚ :=
  xs.flatMap fun x => xs.flatMap fun y =>
    ([x+y,x-y,x*y,x/y] : List ℚ).filter (fun q => decide (0 ≤ q))

def round : ℕ → Std.TreeSet ℚ
  | 0 => Std.TreeSet.ofList [(1 : ℚ)]
  | n+1 => Std.TreeSet.ofList (outputs (round n).toList)

theorem mem_round (n : ℕ) (q : ℚ) : q ∈ round n ↔ q ∈ S n := by
  induction n generalizing q with
  | zero => simp [round, S]; exact eq_comm
  | succ n ih =>
    simp only [round, Std.TreeSet.mem_ofList, List.contains_iff_mem, outputs, List.mem_flatMap,
      Std.TreeSet.mem_toList, ih, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false, S, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x,hx,y,hy,mem,nonneg⟩
      exact ⟨⟨(x,y),⟨hx,hy⟩,mem⟩,nonneg⟩
    · rintro ⟨⟨⟨x,y⟩,⟨hx,hy⟩,mem⟩,nonneg⟩
      exact ⟨x,hx,y,hy,mem,nonneg⟩

theorem count (n : ℕ) : a n = (round n).size := by
  have eq : S n = (round n).toList.toFinset := by ext q; simp [mem_round]
  have nd : (round n).toList.Nodup := (round n).distinct_toList.imp (by
    intro x y h he; subst y; simpa using h)
  rw [a,eq,List.toFinset_card_of_nodup nd, Std.TreeSet.length_toList]
end Reachable
#print axioms Reachable.count
