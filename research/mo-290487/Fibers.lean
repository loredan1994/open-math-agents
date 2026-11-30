import Moments
namespace Vincular
/-- Matching the unrestricted distribution and every positive-anchor fiber
also determines the zero-anchor fiber, including the degenerate ascent that
has no larger third entry. -/
theorem dist_from_positive {β : Type*} [DecidableEq β] (X Y : Multiset (ℕ × β))
    (ht : X.map Prod.snd = Y.map Prod.snd)
    (hp : ∀ k b, 0<k → X.count (k,b) = Y.count (k,b)) : X=Y := by
  let p := fun z : ℕ × β => 0<z.1
  have h : X.filter p = Y.filter p := by
    ext ⟨k,b⟩
    by_cases hk : 0<k
    · rw [Multiset.count_filter_of_pos (p:=p) hk, Multiset.count_filter_of_pos (p:=p) hk]
      exact hp _ _ hk
    · rw [Multiset.count_filter_of_neg (p:=p) hk, Multiset.count_filter_of_neg (p:=p) hk]
  have splitX := Multiset.filter_add_not p X
  have splitY := Multiset.filter_add_not p Y
  let q := fun z : ℕ × β => ¬p z
  have tail : (X.filter q).map Prod.snd = (Y.filter q).map Prod.snd := by
    rw [← splitX, ← splitY, Multiset.map_add, Multiset.map_add, h] at ht
    exact add_left_cancel ht
  have reconstruct (Z : Multiset (ℕ × β)) :
      ((Z.filter q).map Prod.snd).map (Prod.mk 0) = Z.filter q := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (Z.filter q)]
    apply Multiset.map_congr rfl
    rintro ⟨k,b⟩ hb
    have hz := (Multiset.mem_filter.mp hb).2
    have : k=0 := by change ¬0<k at hz; omega
    simp [this]
  have z := congrArg (Multiset.map (Prod.mk 0)) tail
  rw [reconstruct, reconstruct] at z
  calc
    X = _ := splitX.symm
    _ = _ := congrArg₂ (·+·) h z
    _ = Y := splitY

/-- Recover exact success-count fibers after matching all marked-subset
binomial moments within each anchor/record slice. -/
theorem bounded_moment_ext {β : Type*} [DecidableEq β] (n : ℕ) (X Y : Multiset (ℕ × β))
    (xb : ∀ z∈X, z.1 ≤ n) (yb : ∀ z∈Y, z.1 ≤ n)
    (hm : ∀ b j, j ≤ n →
      (∑ k ∈ Finset.range (n+1), X.count (k,b) * k.choose j) =
      ∑ k ∈ Finset.range (n+1), Y.count (k,b) * k.choose j) : X = Y := by
  ext ⟨k,b⟩
  by_cases hk : k ≤ n
  · exact recover_fibers n _ _ (hm b) k hk
  · rw [Multiset.count_eq_zero_of_notMem,Multiset.count_eq_zero_of_notMem]
    · exact fun h => hk (yb _ h)
    · exact fun h => hk (xb _ h)
#print axioms dist_from_positive
#print axioms bounded_moment_ext
end Vincular
