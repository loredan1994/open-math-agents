import Mathlib
namespace Vincular

/-- After fixed slots and values have been removed, transposing the diagram
of the free permutation and reversing its horizontal order matches the two
record statistics, simultaneously at every possible cutoff. -/
def reflectInverse {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans π.symm

def freeEquiv (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := reflectInverse
  invFun ρ := ρ.symm.trans Fin.revPerm
  left_inv π := by ext i; simp [reflectInverse]
  right_inv ρ := by ext i; simp [reflectInverse]

def leftRecSet {n} (π : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (π i).val < d ∧ ∀ j < i, π i < π j)

def rightRecSet {n} (ρ : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => k.rev.val < d ∧ ∀ l > k, ρ k < ρ l)

theorem transposed_records {n} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (leftRecSet π d).map (π.trans Fin.revPerm).toEmbedding =
      rightRecSet (reflectInverse π) d := by
  ext k
  let i := π.symm k.rev
  have hk : (π i).rev = k := by simp [i]
  have hrev (j : Fin n) : k < (π j).rev ↔ π j < π i := by
    conv_lhs => lhs; rw [← hk]
    simp
  have hne (j : Fin n) (h : j ≠ i) : π j ≠ π i := π.injective.ne h
  have he : (∀ j < i, π i<π j) ↔ (∀ l > k, i<π.symm l.rev) := by
    constructor
    · intro h l hl
      let j := π.symm l.rev
      have hj : π j < π i := (hrev j).mp (by simpa [j] using hl)
      by_contra! neg
      change j ≤ i at neg
      rcases neg.lt_or_eq with lt|eq
      · exact (not_lt_of_ge (h j lt).le) hj
      · exact (lt_irrefl _ (eq ▸ hj))
    · intro h j hj
      by_contra! neg
      rcases neg.lt_or_eq with lt|eq
      · have t := h (π j).rev ((hrev j).mpr lt)
        simp only [Fin.rev_rev, Equiv.symm_apply_apply] at t
        exact (not_lt_of_ge hj.le) t
      · exact hne j hj.ne eq
  simp only [leftRecSet, rightRecSet, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Equiv.coe_toEmbedding, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨j,⟨hd,hr⟩,hj⟩
    have e : j=i := by apply π.injective; rw [← Fin.rev_inj, hj,hk]
    subst j
    exact ⟨by simpa [i] using hd, he.mp hr⟩
  · rintro ⟨hd,hr⟩
    exact ⟨i,⟨by simpa [i] using hd, he.mpr hr⟩,hk⟩

theorem record_fibers_match {n} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (leftRecSet π d).card = (rightRecSet (freeEquiv n π) d).card := by
  rw [← show reflectInverse π = freeEquiv n π from rfl, ← transposed_records]
  simp
#print axioms record_fibers_match
end Vincular
