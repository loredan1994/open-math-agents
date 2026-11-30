import OMAStatements.S_oeis_a279144
import Mathlib

-- Credit: @qu1r0ra

open OMA.S_oeis_a279144

private def rule137 (c e w n s : Bool) : Bool :=
  if c then decide ((e.toNat + w.toNat + n.toNat + s.toNat) % 2 = 1)
  else !(e || w || n || s)

private lemma rule137_eq (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule137 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

private lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 137 (t + 1) i j =
      rule137 (cell 137 t i j) (cell 137 t (i + 1) j) (cell 137 t (i - 1) j)
        (cell 137 t i (j + 1)) (cell 137 t i (j - 1)) := by
  exact rule137_eq _ _ _ _ _

private lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
private lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

private lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j,
        ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j,
        ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell_swap (t : ℕ) (i j : ℤ) : cell 137 t j i = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 137 t i j = cell 137 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

private lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 137 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hmod with hm | hm
    · have hm1 : (t + 1) % 2 = 1 := by omega
      simp [hm, hm1, rule137]
    · have hm1 : (t + 1) % 2 ≠ 1 := by omega
      simp [hm, hm1, rule137]

namespace Rule137Frontier

private theorem axis (t : ℕ) : cell 137 t t 0 = decide (t%2=0) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [cell_succ]
    simp only [Nat.cast_succ, add_sub_cancel_right, zero_add, zero_sub]
    rw [ih, cell_outside t _ _ (by omega), cell_outside t _ _ (by omega),
      cell_outside t _ _ (by omega), cell_outside t _ _ (by omega)]
    rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;>
      have hh : (t+1)%2=1-t%2 := by omega
    all_goals simp [rule137,h,hh]

private theorem odd_index (t k : ℕ) (ht : t%2=0) (hk : k%2=1) :
    t.choose k % 2 = 0 := by
  cases t with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
  | succ t =>
    cases k with
    | zero => omega
    | succ k =>
      have h := congrArg (fun n : ℕ => n%2) (Nat.add_one_mul_choose_eq t k)
      change ((t+1)*t.choose k)%2=((t+1).choose (k+1)*(k+1))%2 at h
      rw [Nat.mul_mod (t+1) (t.choose k), Nat.mul_mod ((t+1).choose (k+1)) (k+1)] at h
      simp [ht,hk] at h
      exact h.symm

/-- The first disturbance to reach a site is Pascal's triangle modulo two,
measured relative to the alternating uniform background. The outside-cone
and symmetry lemmas above are from qu1r0ra's parent reduction (PR 37879). -/
theorem cell_frontier (t x y : ℕ) (hxy : x+y=t) :
    cell 137 t x y = (decide (t%2=1) ^^ decide (t.choose x % 2=1)) := by
  induction t generalizing x y with
  | zero =>
    have hx : x=0 := by omega
    have hy : y=0 := by omega
    subst_vars
    decide
  | succ t ih =>
    cases x with
    | zero =>
      have hy : y=t+1 := by omega
      subst y
      rw [Nat.cast_zero, cell_swap, axis]
      rw [Nat.choose_zero_right]
      rcases (show (t+1)%2=0 ∨ (t+1)%2=1 by omega) with h|h <;> simp [h]
    | succ x =>
      cases y with
      | zero =>
        have hx : x+1=t+1 := by omega
        rw [hx, Nat.cast_zero, axis, Nat.choose_self]
        rcases (show (t+1)%2=0 ∨ (t+1)%2=1 by omega) with h|h <;> simp [h]
      | succ y =>
        rw [cell_succ]
        simp only [Nat.cast_succ, add_sub_cancel_right]
        rw [cell_outside t _ _ (by omega),cell_outside t _ _ (by omega)]
        rw [cell_outside t ((x:ℤ)+1) (((y:ℤ)+1)+1) (by omega)]
        rw [← Nat.cast_succ, ← Nat.cast_succ]
        rw [ih x (y+1) (by omega), ih (x+1) y (by omega), Nat.choose_succ_succ]
        have hc : t%2=0 → t.choose x%2=0 ∨ t.choose (x+1)%2=0 := by
          intro ht
          by_cases hx : x%2=1
          · exact Or.inl (odd_index _ _ ht hx)
          · exact Or.inr (odd_index _ _ ht (by omega))
        have hp : (t+1)%2=1-t%2 := by omega
        rw [Nat.add_mod]
        rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;>
          rcases (show t.choose x%2=0 ∨ t.choose x%2=1 by omega) with a|a <;>
          rcases (show t.choose (x+1)%2=0 ∨ t.choose (x+1)%2=1 by omega) with b|b <;>
          simp_all [rule137, Nat.succ_eq_add_one] <;> omega

#print axioms cell_frontier
-- Odd-cell domination and its update follow Connor Anderson (PR 35114) and PR 144256.
private theorem odd_off_near_edge (t : ℕ) (x y : ℕ) (hp : (x+y)%2=1)
    (hxy : x+y=t) : cell 137 (t+1) x y = false := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  have cell_step (t : ℕ) : cell 137 (t+1) = step (cell 137 t) := rfl

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  cases hc : cell 137 (t+1) (x:ℤ) (y:ℤ) with
  | false => rfl
  | true =>
    have ⟨he,_,_,_⟩ := (odd_birth_neighbors (cell_dominated t) x y (by omega)).mp hc
    rw [cell_outside _ _ _ (by omega)] at he
    have ht : t%2=1 := by omega
    simp [ht] at he

/-- One generation behind the wavefront, odd sites are dark. Even sites
have exactly the complementary value to their first wavefront value. -/
theorem cell_frontier_lag_one (t x y : ℕ) (hxy : x+y=t) :
    cell 137 (t+1) x y = (decide (t%2=0) && !cell 137 t x y) := by
  by_cases ht : t%2=0
  · simp only [ht, decide_true, Bool.true_and]
    cases t with
    | zero =>
      have hx : x=0 := by omega
      have hy : y=0 := by omega
      subst_vars
      decide
    | succ t =>
      have neighbor (i j : ℤ) (dist : i.natAbs+j.natAbs=t ∨ t + 1 < i.natAbs + j.natAbs) :
          cell 137 (t+1) i j = false := by
        rcases dist with h|h
        · rw [cell_natAbs]
          exact odd_off_near_edge t _ _ (by omega) h
        · rw [cell_outside _ _ _ h]
          simp [ht]
      rw [cell_succ]
      rw [neighbor ((x:ℤ)+1) y (by omega), neighbor ((x:ℤ)-1) y (by omega),
        neighbor x ((y:ℤ)+1) (by omega), neighbor x ((y:ℤ)-1) (by omega)]
      cases cell 137 (t+1) (x:ℤ) (y:ℤ) <;> decide
  · simp [ht,odd_off_near_edge t x y (by omega) hxy]

#print axioms cell_frontier_lag_one
end Rule137Frontier
