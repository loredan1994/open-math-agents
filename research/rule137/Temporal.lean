import OMAStatements.S_oeis_a279144

namespace Rule137Temporal
open OMA.S_oeis_a279144

/-- The times when an even-parity site is dark are isolated, and at least one
of any three consecutive times is dark. The domination proof below comes from
Connor Anderson's PR 35114 in its A279144 adaptation in PR 144256. -/
theorem even_gaps (t : ℕ) (x y : ℤ) (hp : (x+y)%2=0) :
    (cell 137 t x y=false → cell 137 (t+1) x y=true) ∧
    (cell 137 t x y=true → cell 137 (t+1) x y=true → cell 137 (t+2) x y=false) := by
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

  constructor
  · exact dark_even_birth (cell_dominated t) x y hp
  · intro hc hc1
    have off (i j : ℤ) (h : (i+j)%2=1)
        (adj : (i+1=x ∧ j=y) ∨ (i-1=x ∧ j=y) ∨ (i=x ∧ j+1=y) ∨ (i=x ∧ j-1=y)) :
        cell 137 (t+1) i j = false := by
      cases hv : cell 137 (t+1) i j with
      | false => rfl
      | true =>
        obtain ⟨he,hw,hn,hs⟩ := (odd_birth_neighbors (cell_dominated t) i j h).mp hv
        rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
    have e := off (x+1) y (by omega) (Or.inr (Or.inl ⟨by omega,rfl⟩))
    have w := off (x-1) y (by omega) (Or.inl ⟨by omega,rfl⟩)
    have n := off x (y+1) (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩)))
    have s := off x (y-1) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl,by omega⟩)))
    change step (cell 137 (t+1)) x y=false
    simp only [step,hc1,e,w,n,s]
    decide

#print axioms even_gaps
end Rule137Temporal
