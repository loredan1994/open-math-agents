import AnchorMap

/-! Deletion of arbitrary prescribed entries of a permutation. The prescribed
entries form a partial bijection, so the remaining entries are an unrestricted
bijection from the unoccupied positions to the unused values. -/
namespace Vincular.Pins

variable {α : Type*} [DecidableEq α]

abbrev Graph (α : Type*) := Finset (α × α)
def slots (G : Graph α) := G.image Prod.fst
def letters (G : Graph α) := G.image Prod.snd

def Compatible (G : Graph α) : Prop :=
  (∀ i x y, (i,x)∈G → (i,y)∈G → x=y) ∧ (∀ i j x, (i,x)∈G → (j,x)∈G → i=j)

def Matches (G : Graph α) (π : Equiv.Perm α) := ∀ i x, (i,x)∈G → π i=x

private theorem has_letter (G : Graph α) (i : slots G) : ∃ x, (i.val,x)∈G := by
  obtain ⟨⟨j,x⟩,h,e⟩ := Finset.mem_image.mp i.property
  exact ⟨x,by simpa only [←e] using h⟩
private theorem has_slot (G : Graph α) (x : letters G) : ∃ i, (i,x.val)∈G := by
  obtain ⟨⟨i,y⟩,h,e⟩ := Finset.mem_image.mp x.property
  exact ⟨i,by simpa only [←e] using h⟩

noncomputable def prescribed (G : Graph α) (h : Compatible G) : slots G ≃ letters G where
  toFun i := ⟨(has_letter G i).choose,Finset.mem_image.mpr ⟨_,(has_letter G i).choose_spec,rfl⟩⟩
  invFun v := ⟨(has_slot G v).choose,Finset.mem_image.mpr ⟨_,(has_slot G v).choose_spec,rfl⟩⟩
  left_inv i := Subtype.ext (h.2 _ _ _ (has_slot G _).choose_spec (has_letter G i).choose_spec)
  right_inv v := Subtype.ext (h.1 _ _ _ (has_letter G _).choose_spec (has_slot G v).choose_spec)

theorem prescribed_eq {G : Graph α} (h : Compatible G) (i : slots G) {x : α} (hx : (i.val,x)∈G) :
    (prescribed G h i).val = x := h.1 _ _ _ (has_letter G i).choose_spec hx

abbrev OpenSlots (G : Graph α) := ↥((↑(slots G) : Set α)ᶜ)
abbrev OpenLetters (G : Graph α) := ↥((↑(letters G) : Set α)ᶜ)

noncomputable def deletePins (G : Graph α) (h : Compatible G) :
    {π : Equiv.Perm α // Matches G π} ≃ (OpenSlots G ≃ OpenLetters G) := by
  classical
  apply Equiv.trans _ (Equiv.Set.compl (prescribed G h))
  apply Equiv.subtypeEquivRight
  intro π
  constructor
  · intro m i
    exact m _ _ (has_letter G i).choose_spec
  · intro m i x hx
    let u : slots G := ⟨i,Finset.mem_image.mpr ⟨_,hx,rfl⟩⟩
    exact (m u).trans (prescribed_eq h u hx)

@[simp] theorem deletePins_apply {G : Graph α} (h : Compatible G) (π : {π : Equiv.Perm α // Matches G π})
    (i : OpenSlots G) : (deletePins G h π i).val = π.val i := by rfl

theorem count [Fintype α] (G : Graph α) (h : Compatible G) :
    Nat.card {π : Equiv.Perm α // Matches G π} = (Fintype.card α - (slots G).card).factorial := by
  classical
  have c : Fintype.card (OpenSlots G) = Fintype.card (OpenLetters G) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set]
    congr 1
    exact Fintype.card_congr (prescribed G h)
  rw [Nat.card_congr (deletePins G h),Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq c),Fintype.card_compl_set]
  simp

def marks {N : ℕ} (J : Finset (Fin N)) : Graph (Fin (N+1)) :=
  J.image fun j => (j.castSucc,j.succ)

theorem marks_mem {N : ℕ} {J : Finset (Fin N)} {i x : Fin (N+1)} :
    (i,x)∈ marks J ↔ ∃ j∈J, j.castSucc=i ∧ j.succ=x := by
  simp [marks]

theorem marks_compatible {N : ℕ} (J : Finset (Fin N)) : Compatible (marks J) := by
  constructor
  · intro i x y hx hy
    obtain ⟨j,_,rfl,rfl⟩ := marks_mem.mp hx
    obtain ⟨k,_,eq,rfl⟩ := marks_mem.mp hy
    simpa using congrArg Fin.succ (Fin.castSucc_injective _ eq.symm)
  · intro i j x hi hj
    obtain ⟨a,_,rfl,rfl⟩ := marks_mem.mp hi
    obtain ⟨b,_,rfl,eq⟩ := marks_mem.mp hj
    simpa using congrArg Fin.castSucc (Fin.succ_injective _ eq.symm)

theorem insert_compatible {G : Graph α} (h : Compatible G) (i x : α)
    (hslot : ∀ y, (i,y)∈G → y=x) (hval : ∀ j, (j,x)∈G → j=i) : Compatible (insert (i,x) G) := by
  constructor
  · intro j a b ha hb
    rcases Finset.mem_insert.mp ha with eq|ha <;> rcases Finset.mem_insert.mp hb with eq'|hb
    · simp_all
    · cases eq; exact (hslot _ hb).symm
    · cases eq'; exact hslot _ ha
    · exact h.1 _ _ _ ha hb
  · intro a b j ha hb
    rcases Finset.mem_insert.mp ha with eq|ha <;> rcases Finset.mem_insert.mp hb with eq'|hb
    · simp_all
    · cases eq; exact (hval _ hb).symm
    · cases eq'; exact hval _ ha
    · exact h.2 _ _ _ ha hb

theorem matches_insert {G : Graph α} {i x : α} {π : Equiv.Perm α} :
    Matches (insert (i,x) G) π ↔ π i=x ∧ Matches G π := by
  constructor
  · intro m; exact ⟨m _ _ (by simp), fun j y hy => m _ _ (Finset.mem_insert_of_mem hy)⟩
  · rintro ⟨atPin,rest⟩ j y hy
    rcases Finset.mem_insert.mp hy with eq|old
    · cases eq; exact atPin
    · exact rest _ _ old

theorem matches_marks {N : ℕ} {J : Finset (Fin N)} {π : Equiv.Perm (Fin (N+1))} :
    Matches (marks J) π ↔ ∀ j∈J, π j.castSucc = j.succ := by
  constructor
  · intro m j hj;exact m _ _ (marks_mem.mpr ⟨j,hj,rfl,rfl⟩)
  · intro m i x hx
    rcases marks_mem.mp hx with ⟨j,h,rfl,rfl⟩
    exact m j h

def onePins {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) := insert (p,0) (marks J)

def twoPins {N : ℕ} (J : Finset (Fin (N+1))) (p q : Fin (N+2)) := insert (q,1) (onePins J p)

theorem one_compatible {N : ℕ} {J : Finset (Fin N)} {p : Fin (N+1)}
    (free : ∀ j∈J, j.castSucc≠p) : Compatible (onePins J p) := by
  apply insert_compatible (marks_compatible J)
  · intro y h
    rcases marks_mem.mp h with ⟨j,hj,e,_⟩
    exact False.elim (free _ hj e)
  · intro i h
    rcases marks_mem.mp h with ⟨j,_,_,e⟩
    exact False.elim (Fin.succ_ne_zero _ e)

/-- The pin for 2 may already be present as the superdiagonal mark in the
first position. The biconditional includes this overlap without double counting. -/
theorem two_compatible {N : ℕ} {J : Finset (Fin (N+1))} {p q : Fin (N+2)}
    (ne : q≠p) (free : ∀ j∈J, j.castSucc≠p)
    (overlap : ∀ j∈J, j.castSucc=q ↔ j=0) : Compatible (twoPins J p q) := by
  apply insert_compatible (one_compatible free)
  · intro y h
    rcases Finset.mem_insert.mp h with pair|old
    · exact False.elim (ne (congrArg Prod.fst pair))
    · rcases marks_mem.mp old with ⟨j,hj,e,rfl⟩
      have z := (overlap j hj).mp e
      subst j; rfl
  · intro i h
    rcases Finset.mem_insert.mp h with pair|old
    · have eq : (1 : Fin (N+2)) = 0 := congrArg Prod.snd pair
      simp at eq
    · rcases marks_mem.mp old with ⟨j,hj,rfl,e⟩
      apply (overlap j hj).mpr
      exact Fin.succ_injective _ (show j.succ = (0 : Fin (N+1)).succ from e)

@[simp] theorem slots_insert (G : Graph α) (i x : α) : slots (insert (i,x) G) = insert i (slots G) := by
  simp [slots]

@[simp] theorem slots_marks {N : ℕ} (J : Finset (Fin N)) : slots (marks J) = J.map Fin.castSuccEmb := by
  ext i
  simp [slots, marks, Finset.mem_map, Finset.mem_image, Function.comp_def]

#print axioms count
#print axioms two_compatible
end Vincular.Pins
