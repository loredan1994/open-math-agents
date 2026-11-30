import OMAStatements.S_oeis_a279144

namespace Rule137Temporal
open OMA.S_oeis_a279144

/-- For an odd site, the next bit is determined by these four even sites. -/
def darkCross (t : ℕ) (x y : ℤ) : Bool :=
  !(cell 137 t (x+1) y || cell 137 t (x-1) y ||
    cell 137 t x (y+1) || cell 137 t x (y-1))

/-- An exact recurrence on the even sublattice using two successive time
levels. The domination argument is due to Connor Anderson (PR 35114) and
is used here in the A279144 formulation from PR 144256. -/
theorem even_only (t : ℕ) (x y : ℤ) (hp : (x+y)%2=0) :
    cell 137 (t+2) x y = (!cell 137 (t+1) x y ||
    (darkCross t (x+1) y ^^ darkCross t (x-1) y ^^
      darkCross t x (y+1) ^^ darkCross t x (y-1))) := by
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

  have odd (i j : ℤ) (p : (i+j)%2=1) : cell 137 (t+1) i j = darkCross t i j := by
    apply Bool.eq_iff_iff.mpr
    change step (cell 137 t) i j = true ↔ _
    rw [odd_birth_neighbors (cell_dominated t) i j p]
    simp [darkCross, and_assoc]
  rw [← odd (x+1) y (by omega), ← odd (x-1) y (by omega),
    ← odd x (y+1) (by omega), ← odd x (y-1) (by omega)]
  change step (cell 137 (t+1)) x y = _
  cases hc : cell 137 (t+1) x y with
  | false => simp [dark_even_birth (cell_dominated (t+1)) x y hp hc]
  | true =>
    unfold step
    rw [hc]
    cases cell 137 (t+1) (x+1) y <;> cases cell 137 (t+1) (x-1) y <;>
      cases cell 137 (t+1) x (y+1) <;> cases cell 137 (t+1) x (y-1) <;> decide

#print axioms even_only
end Rule137Temporal
