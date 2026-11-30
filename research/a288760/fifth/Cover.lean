import Tables
namespace Reachable.Natural
open OMA.S_oeis_a288760

def unpackNums : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, bits => bits % 131072 :: unpackNums k (bits >>> 17)

def flags : List ℕ → ℕ
  | [] => 0
  | i :: is => (1 <<< i) ||| flags is

theorem flag_mem (xs : List ℕ) (n : ℕ) : (flags xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [flags]
  | cons j xs ih =>
    simp only [flags,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    grind

theorem unpack_length (k bits : ℕ) : (unpackNums k bits).length = k := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih => simp [unpackNums,ih]

inductive Cover
  | leaf (den count packed mask : ℕ)
  | fork (pivot : ℕ) (l r : Cover)

namespace Cover
def lookup : Cover → ℕ → ℕ
  | .leaf den _ _ mask, d => if d = den then mask else 0
  | .fork pivot l r, d => if d < pivot then lookup l d else lookup r d

def valid : Cover → Bool
  | .leaf _ k bits mask => decide (flags (unpackNums k bits) = mask)
  | .fork _ l r => valid l && valid r

def capacity : Cover → ℕ
  | .leaf _ k _ _ => k
  | .fork _ l r => capacity l + capacity r

def points : Cover → List Frac
  | .leaf den k bits _ => (unpackNums k bits).map (fun a => (a,den))
  | .fork _ l r => points l ++ points r

theorem length_points (tree : Cover) : tree.points.length = tree.capacity := by
  induction tree <;> simp_all [points,capacity,unpack_length]

theorem member (tree : Cover) (ok : tree.valid = true) (x : Frac)
    (hit : (tree.lookup x.2).testBit x.1 = true) : x ∈ tree.points := by
  induction tree with
  | leaf d k bits mask =>
    obtain ⟨a,b⟩ := x
    change (if b = d then mask else 0).testBit a = true at hit
    by_cases h : b = d
    · subst b
      have he : flags (unpackNums k bits) = mask := of_decide_eq_true ok
      simp [← he,flag_mem] at hit
      exact List.mem_map.mpr ⟨a,hit,rfl⟩
    · simp [h] at hit
  | fork pivot l r hl hr =>
    simp only [valid,Bool.and_eq_true] at ok
    simp only [lookup] at hit
    simp only [points,List.mem_append]
    split at hit
    · exact Or.inl (hl ok.1 hit)
    · exact Or.inr (hr ok.2 hit)
end Cover

def checkRow (c : Cover) (x : Frac) : Bool :=
  table4.all (fun y => (ops x y).all (fun r =>
    let w := norm r
    (c.lookup w.2).testBit w.1))

theorem upper_bound (c : Cover) (good : c.valid = true)
    (rows : ∀ x ∈ table4, checkRow c x = true) : (S 5).card ≤ c.capacity := by
  have hx := reps_next reps4 (by decide +kernel)
  have incl : S 5 ⊆ (c.points.map val).toFinset := by
    intro q hq
    obtain ⟨w,hw,eq⟩ := (hx q).mpr hq
    change w ∈ (Std.TreeSet.ofList (table4.flatMap fun x => table4.flatMap fun y =>
      (ops x y).map norm) lexOrd.compare).toList at hw
    simp only [Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,
      List.mem_flatMap,List.mem_map] at hw
    obtain ⟨x,hx',y,hy,r,hr,rfl⟩ := hw
    have hrow := List.all_eq_true.mp (rows x hx') y hy
    have hit := List.all_eq_true.mp hrow r hr
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,c.member good _ hit,eq⟩)
  calc
    _ ≤ _ := Finset.card_le_card incl
    _ ≤ _ := List.toFinset_card_le _
    _ = _ := by simp [c.length_points]
end Reachable.Natural
#print axioms Reachable.Natural.upper_bound
