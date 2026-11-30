import Mathlib

namespace HardinMask
def cover : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| cover xs

theorem includes (xs : List ℕ) (k : ℕ) : (cover xs).testBit k = true ↔ k∈xs := by
  induction xs with
  | nil => simp [cover]
  | cons x xs ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem append (xs ys : List ℕ) : cover (xs++ys)=cover xs ||| cover ys := by
  induction xs with
  | nil => simp [cover]
  | cons x xs ih => simp [cover,ih,Nat.or_assoc]

theorem cert {xs : List ℕ} {n : ℕ} (bits : cover xs=2^n-1) (size : xs.length=n) :
    (List.range n).Perm xs := by
  apply List.Subperm.perm_of_length_le (List.Nodup.subperm List.nodup_range ?_)
  · simp [size]
  · intro k hk
    apply (includes xs k).mp
    rw [bits,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (List.mem_range.mp hk)

end HardinMask
#print axioms HardinMask.cert
