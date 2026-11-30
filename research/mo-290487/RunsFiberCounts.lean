import RunsFiberWords
import Counts
namespace Vincular.Runs
open OMA.S_mo_290487

def leftObs {n : ℕ} (k : Option ℕ) (a : ℕ) (π : PermN n) : Prop :=
  (k=none ∨ k=some (Lstat π).1) ∧ (Lstat π).2.1=a

noncomputable def leftSlice {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) :=
  ((slice (@Lstat n) k a r).filter fun π => E ⊆ leftMarks π)

theorem leftSlice_mem {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) (π : PermN n) :
    π∈leftSlice k a r E ↔ (E ⊆ leftMarks π) ∧ leftObs k a π ∧ (Lstat π).2.2.2=r := by
  simp [leftSlice,slice,leftObs,and_assoc,and_left_comm,and_comm]

private def rawEquiv {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) :
    {π // π∈leftSlice k a r E} ≃
    {v : {u : {π : PermN n // E ⊆ leftMarks π} // leftObs k a u.val} // (Lstat v.val.val).2.2.2=r} where
  toFun π := let h := (leftSlice_mem _ _ _ _ _).mp π.property
             ⟨⟨⟨π.val,h.1⟩,h.2.1⟩,h.2.2⟩
  invFun v := ⟨v.val.val.val,(leftSlice_mem _ _ _ _ _).mpr ⟨v.val.val.property,v.val.property,v.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem free_cutoff {n : ℕ} (E : Finset (Fin (n+1))) (a : ℕ) (s : Word)
    (sub : ∀ x∈a::s,x∈surviving E) (lo : ∀ x∈s,a≤x) :
    ((freeAlphabet (surviving E) (a::s)).filter (·<a)).card = cutoff a E := by
  have ha := surviving_mem.mp (sub a (by simp))
  rw [free_rank (u:=surviving E) (p:=a::s) (contract_nodup _ (List.nodup_range' 1)) a (by simpa using lo)]
  rw [surviving,canonical_rank E a (by omega)]
  unfold cutoff
  congr 2
  apply Finset.filter_congr
  intro i hi
  have forbid := ha.2.2 i hi
  omega

set_option maxHeartbeats 2500000 in
theorem registered_prefix_count {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) (s : Word)
    (pn : (a::s).Nodup) (sub : ∀ x∈a::s,x∈surviving E) (lo : ∀ x∈s,a≤x)
    (obs : ∀ π : {π : PermN n // E ⊆ leftMarks π}, leftObs k a π.val ↔
      (a::s) <+: (canonicalEquiv E (markedWords E π)).val) :
    (leftSlice k a r E).card = leftCount (freeSize n E (a::s).length) (cutoff a E) r := by
  let A := freeAlphabet (surviving E) (a::s)
  let lift := (markedWords E).subtypeEquiv (p:=fun π => leftObs k a π.val)
    (q:=fun w => (a::s) <+: (canonicalEquiv E w).val) obs
  let f := lift.trans (markedFreeEquiv E (a::s) pn sub)
  have ok (v : {u : {π : PermN n // E ⊆ leftMarks π} // leftObs k a u.val}) :
      (Lstat v.val.val).2.2.2 = 1+(leftRecSet (f v) (cutoff a E)).card := by
    have h := free_record_weight E a s pn sub lo (lift v)
    rw [free_cutoff E a s sub lo] at h
    exact h
  have normalized : (leftSlice k a r E).card = leftCount A.card (cutoff a E) r := by
    rw [←Fintype.card_coe]
    apply Fintype.card_congr
    apply (rawEquiv k a r E).trans
    exact f.subtypeEquiv (fun v => by rw [ok])
  rw [show A.card = freeSize n E (a::s).length from canonical_free_size E _ pn sub] at normalized
  exact normalized

theorem singleton_prefix {a : ℕ} {w : Word} : [a] <+: w ↔ starts a w := by
  constructor <;> rintro ⟨r,rfl⟩ <;> exact ⟨r,rfl⟩
theorem pair_prefix {a b : ℕ} {w : Word} : [a,b] <+: w ↔ startsTwo a b w := by
  constructor <;> rintro ⟨r,rfl⟩ <;> exact ⟨r,rfl⟩

theorem count_none {n a r : ℕ} (E : Finset (Fin (n+1))) (ha : 0<a) (hi : a≤n+2)
    (forb : ∀ i∈E, i.val+2≠a) :
    (leftSlice none a r E).card = leftCount (freeSize n E 1) (cutoff a E) r := by
  apply registered_prefix_count (s:=[]) (pn:=by simp) (lo:=by simp)
  · simpa using (surviving_mem (E:=E)).mpr ⟨ha,hi,forb⟩
  · intro π
    rw [singleton_prefix,←canonical_starts]
    change leftObs none a π.val ↔ starts a (word π.val)
    rw [start_entry]
    simp [leftObs,leftStats]

theorem leftObs_positive {n k a : ℕ} (π : PermN n) (hk : 0<k) :
    leftObs (some k) a π ↔ a<n+2-k ∧ k≤n+2 ∧ startsTwo a (n+2-k) (word π) := by
  rw [startsTwo_entry]
  rw [←positive_left_iff π hk]
  simp [leftObs,leftStats,eq_comm]

theorem count_pair {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (hkn : k≤n+2) (ha : 0<a) (ab : a<n+2-k) (forb : ∀ i∈E,i.val+2≠a)
    (unmarked : a∉edges E) (second : ∀ i∈E, i.val+2≠n+2-k) :
    (leftSlice (some k) a r E).card = leftCount (freeSize n E 2) (cutoff a E) r := by
  let b := n+2-k
  have av : a∈surviving E := surviving_mem.mpr ⟨ha,by omega,forb⟩
  have bv : b∈surviving E := surviving_mem.mpr ⟨by dsimp [b]; omega,by dsimp [b]; omega,second⟩
  apply registered_prefix_count (s:=[b]) (pn:=by simp [show a≠b by dsimp [b]; omega])
    (sub:=by simp [av,bv]) (lo:=by simp [b]; omega)
  intro π
  rw [leftObs_positive π.val hk,pair_prefix]
  have h := canonical_two E (markedWords E π) a b
  simp only [unmarked,if_false] at h
  simp only [ab,hkn,true_and]; exact h

theorem count_collapsed {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (hkn : k≤n+2) (ha : 0<a) (adj : n+2-k=a+1) (forb : ∀ i∈E,i.val+2≠a)
    (marked : a∈edges E) :
    (leftSlice (some k) a r E).card = leftCount (freeSize n E 1) (cutoff a E) r := by
  have av : a∈surviving E := surviving_mem.mpr ⟨ha,by omega,forb⟩
  apply registered_prefix_count (s:=[]) (pn:=by simp) (sub:=by simp [av]) (lo:=by simp)
  intro π
  rw [leftObs_positive π.val hk,singleton_prefix]
  have h := canonical_two E (markedWords E π) a (a+1)
  simp only [marked,if_true,true_and] at h
  simp only [adj,hkn,Nat.lt_succ_self,true_and]; exact h

end Vincular.Runs
