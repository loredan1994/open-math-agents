import JoinCore
import HistLiteral
import Histogram
namespace GridJoin
open HistAudit GridCRTData

theorem atom_eval_list (as : List Atom) (n : Nat) (f : Nat → Int) :
    HistFold.eval f (as.map (atomTerm n)) = (as.map (fun a => a.value n f)).sum := by
  simp only [HistFold.eval,List.map_map]
  congr 1
  exact List.map_congr_left (fun a _ => eval_atom n a f)

theorem single_eval (n : Nat) (hn : 13 ≤ n) (f : Nat → Int) :
    (singleAtoms.map (fun a => a.value n f)).sum =
      ∑ b ∈ HardinGrow.allGood n, f (GridPacked.pack (GridBoardCoefficient.weight b)) := by
  rw [←atom_eval_list]
  change HistFold.eval f ((HardinSingleTable.ignored :: HardinSingleTable.data).map (HardinSingleTable.term n)) = _
  have z : HardinSingleTable.term n HardinSingleTable.ignored=(0,0) := rfl
  rw [List.map_cons,z]
  change 0*f 0 + HistFold.eval f (HardinSingleTable.table n) = _
  rw [zero_mul,zero_add,HardinSingleTable.exact n hn]

theorem atom_eval_buckets {e : Nat → Atom} (bs : List (Bucket e)) (as : List Atom)
    (eq : bs.map Bucket.data = as) (n : Nat) (f : Nat → Int) :
    (as.map (fun a => a.value n f)).sum = HistFold.eval f (numericTerms n bs) := by
  rw [←atom_eval_list,←eq,List.map_map]
  rfl

end GridJoin
