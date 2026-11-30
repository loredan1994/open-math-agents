import Natural
namespace Reachable.Natural
open OMA.S_oeis_a288760

def norm (w : Frac) : Frac :=
  (w.1 / w.1.gcd w.2, w.2 / w.1.gcd w.2)
theorem norm_val (w : Frac) : val (norm w) = val w := by
  obtain ⟨a,b⟩ := w
  by_cases h : b = 0
  · simp [val,norm,h]
  · have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero h)
    have hq : ((Nat.gcd a b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    simp only [val, norm, Nat.cast_div (Nat.gcd_dvd_left a b) hq,
      Nat.cast_div (Nat.gcd_dvd_right a b) hq]
    field_simp

local instance : Ord Frac := lexOrd

def next (xs : List Frac) : List Frac :=
  (Std.TreeSet.ofList (xs.flatMap fun x => xs.flatMap fun y => (ops x y).map norm)).toList

def Reps (xs : List Frac) (s : Finset ℚ) : Prop :=
  ∀ q : ℚ, (∃ w ∈ xs, val w = q) ↔ q ∈ s

theorem reps_next {xs : List Frac} {n : ℕ} (hx : Reps xs (S n))
    (hd : ∀ x ∈ xs, 0 < x.2) : Reps (next xs) (S (n+1)) := by
  intro q
  simp only [next, Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList, List.contains_iff_mem,
    List.mem_flatMap, List.mem_map, S, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨x,hX,y,hY,w,hw,rfl⟩,he⟩
    rw [norm_val] at he
    obtain ⟨hrs,hpos⟩ := (values x y (hd _ hX) (hd _ hY) q).mp ⟨w,hw,he⟩
    exact ⟨⟨(val x,val y),⟨(hx _).mp ⟨x,hX,rfl⟩,(hx _).mp ⟨y,hY,rfl⟩⟩,hrs⟩,hpos⟩
  · rintro ⟨⟨⟨a,b⟩,⟨ha,hb⟩,hrs⟩,hpos⟩
    obtain ⟨x,hX,rfl⟩ := (hx _).mpr ha
    obtain ⟨y,hY,rfl⟩ := (hx _).mpr hb
    obtain ⟨w,hw,he⟩ := (values x y (hd _ hX) (hd _ hY) q).mpr ⟨hrs,hpos⟩
    exact ⟨norm w,⟨x,hX,y,hY,w,hw,rfl⟩,(norm_val w).trans he⟩
end Reachable.Natural
#print axioms Reachable.Natural.reps_next
