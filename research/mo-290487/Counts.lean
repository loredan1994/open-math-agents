import Registered
import RecordTranspose
namespace Vincular

def freeSize {N : ℕ} (n : ℕ) (E : Finset (Fin N)) (c : ℕ) := n+2-E.card-c
def cutoff {N : ℕ} (a : ℕ) (E : Finset (Fin N)) :=
  a-1-(E.filter fun i => i.val<a-1).card

noncomputable def leftCount (m d r : ℕ) := Fintype.card
  {π : Equiv.Perm (Fin m) // 1+(leftRecSet π d).card=r}
noncomputable def rightCount (m d r : ℕ) := Fintype.card
  {π : Equiv.Perm (Fin m) // 1+(rightRecSet π d).card=r}

theorem counts_equal (m d r : ℕ) : leftCount m d r = rightCount m d r := by
  apply Fintype.card_congr
  apply (freeEquiv m).subtypeEquiv
  intro π
  rw [record_fibers_match]

theorem markFor_eq {n a : ℕ} (ha : a ≤ n+2) :
    markFor n a = markRelabel (n+1) (a-1) (by omega) := by
  unfold markFor
  congr 1
  omega

theorem mapped_boundary {n a} (ha : a ≤ n+2) (E : Finset (Fin (n+1))) :
    (∀ j∈E.map (markFor n a).toEmbedding, j.val ≠ n+1-(a-1)) ↔
    (∀ i∈E, i.val+1 ≠ a-1) := by
  rw [markFor_eq ha]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp]
  constructor
  · intro h i hi hi'
    exact h _ i hi rfl ((mark_forbidden (by omega) i).mpr hi')
  · intro h _ i hi eq
    subst_vars
    exact fun hy => h i hi ((mark_forbidden (by omega) i).mp hy)

theorem mapped_cutoff {n a} (ha : 0<a) (hb : a ≤ n+2) (E : Finset (Fin (n+1)))
    (boundary : ∀ i∈E, i.val+1 ≠ a-1) :
    n+1-(n+2-a)-((E.map (markFor n a).toEmbedding).filter fun j => n+2-a<j.val).card = cutoff a E := by
  have h := marked_prefix (N:=n+1) (a:=a-1) (by omega) E
  rw [← markFor_eq hb] at h
  have b := (mapped_boundary hb E).mpr boundary
  have eq : n+1-(a-1)=n+2-a := by omega
  rw [eq] at h b
  have filtereq :
      ((E.map (markFor n a).toEmbedding).filter fun j => n+2-a<j.val) =
      ((E.map (markFor n a).toEmbedding).filter fun j => n+2-a≤j.val) := by
    apply Finset.filter_congr
    intro j hj
    have := b j hj
    omega
  rw [filtereq,h]
  unfold cutoff
  congr 1
  omega
end Vincular
