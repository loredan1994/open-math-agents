import CompositeDescent
namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

/-- Every v-smooth cofactor t in the upper multiplicative window before p
requires a separate earlier use of precisely v. -/
theorem smooth_window_hit (h : IsSeq a) {p k v t : ℕ} (hp : p.Prime)
    (x : a (k+3)=v*p) (pick : sel a h k=v) (comp : ¬v.Prime)
    (minimal : ∀ j < k+3, ∀ u, u ∣ v → a j ≠ u*p)
    (tp : 0<t) (lt : t<p) (cap : p<t*v.minFac) (smooth : ∃ e, t ∣ v^e) :
    ∃ l < k, sel a h l = v ∧ a (l+3) = v*t := by
  have V := sel_spec h k
  rw [pick] at V
  have low : v*t < a (k+3) := x ▸ Nat.mul_lt_mul_of_pos_left lt (by have := V.1; omega)
  obtain ⟨j,hj,ej⟩ := smaller_seen h V.2.2.2.2 (Nat.mul_pos (by have := V.1; omega) tp)
    (dvd_mul_right ..) low
  have vv : 3 < v := by
    have ht := V.1
    by_contra! sm
    rcases (show v=2 ∨ v=3 by omega) with rfl|rfl
    · exact comp Nat.prime_two
    · exact comp Nat.prime_three
  have j3 : 3 ≤ j := by
    have upper : v ≤ a j := ej ▸ Nat.le_mul_of_pos_right v tp
    by_contra! sm
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with eq|eq|eq <;>
      simp [eq,h.1,h.2.1,h.2.2.1] at upper <;> omega
  obtain ⟨l,el⟩ : ∃ l, j=l+3 := ⟨j-3,by omega⟩
  have y : a (l+3)=v*t := el ▸ ej
  let d := sel a h l
  have D := sel_spec h l
  have dv : d ∣ v := by
    obtain ⟨e,he⟩ := smooth
    apply (D.2.1.dvd_pow_iff_dvd (n:=e+1) (by omega)).mp
    rw [pow_succ']
    exact D.2.2.2.1.trans (y ▸ Nat.mul_dvd_mul_left v he)
  have u : a (l+3) ≤ d*p := by
    by_contra! large
    obtain ⟨m,hm,em⟩ := smaller_seen h D.2.2.2.2 (Nat.mul_pos (by have := D.1; omega) hp.pos)
      (dvd_mul_right ..) large
    exact minimal m (by omega) d dv em
  have deq : d = v := by
    obtain ⟨c,ec⟩ := dv
    by_contra ne
    have c2 : 2≤c := by
      by_contra! sm
      rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp_all
    have sc : v.minFac ≤ c := Nat.minFac_le_of_dvd c2 (ec ▸ dvd_mul_left _ _)
    have b := Nat.mul_le_mul_left t sc
    rw [y,ec,Nat.mul_assoc] at u
    have a' := Nat.le_of_mul_le_mul_left u (show 0 < d by have := D.1; dsimp [d]; omega)
    rw [Nat.mul_comm c t] at a'
    omega
  exact ⟨l,by omega,deq,y⟩


/-- The family needs distinct source positions having radical v. At the
following position v must still divide the term, before the output v*t. -/
theorem smooth_window_sources (h : IsSeq a) {p k v : ℕ} (hp : p.Prime)
    (x : a (k+3)=v*p) (pick : sel a h k=v) (comp : ¬v.Prime)
    (minimal : ∀ j < k+3, ∀ u, u ∣ v → a j ≠ u*p) (T : Finset ℕ)
    (win : ∀ t ∈ T, 0<t ∧ t<p ∧ p<t*v.minFac ∧ ∃ e, t ∣ v^e) :
    ∃ f : T → Fin k, Function.Injective f ∧ ∀ t,
      rad (a ((f t).val+1)) = v ∧ v ∣ a ((f t).val+2) ∧ a ((f t).val+3) = v*t.val := by
  classical
  have hits (t : T) : ∃ l : Fin k, sel a h l.val = v ∧ a (l.val+3) = v*t.val := by
    obtain ⟨pos,lt,cap,sm⟩ := win _ t.property
    obtain ⟨l,lk,sv,et⟩ := smooth_window_hit h hp x pick comp minimal pos lt cap sm
    exact ⟨⟨l,lk⟩,sv,et⟩
  choose f hf using hits
  have vp : 0<v := by have := (sel_spec h k).1; omega
  refine ⟨f,?_,?_⟩
  · intro t u eq
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_left vp
    rw [← (hf t).2, ← (hf u).2,eq]
  · intro t
    have S := sel_spec h (f t).val
    rw [(hf t).1] at S
    rcases S.2.2.2.2 with mem|⟨empty,eq⟩
    · exact False.elim (comp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1))
    · refine ⟨eq.symm,?_,(hf t).2⟩
      rw [eq,rad,Nat.prod_primeFactors_dvd_iff (pos_term h _).ne']
      intro b hb
      apply Nat.mem_primeFactors.mpr
      refine ⟨Nat.prime_of_mem_primeFactors hb, ?_, (pos_term h _).ne'⟩
      by_contra nb
      have mem : b ∈ newPrimes (a ((f t).val+1)) (a ((f t).val+2)) :=
        Finset.mem_filter.mpr ⟨hb,nb⟩
      simp [empty] at mem
end Lag357992
#print axioms Lag357992.smooth_window_sources
