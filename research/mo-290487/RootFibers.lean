import DoubleCount
import AnchoredFibers
import RunsStats
namespace Vincular
open OMA.S_mo_290487

/-- Keep the first value and record count, and optionally fix the anchor count. -/
def slice {α : Type} [Fintype α] (f : α → Stats) (k : Option ℕ) (a r : ℕ) : Finset α :=
  Finset.univ.filter fun i => (k = none ∨ k = some (f i).1) ∧ (f i).2.1 = a ∧ (f i).2.2.2 = r

def observations {α : Type} [Fintype α] (f : α → Stats) : Multiset Stats :=
  Finset.univ.val.map f

theorem total_coeff {α : Type} [Fintype α] (f : α → Stats) (a r t : ℕ) :
    ((observations f).map omitAnchor).count (t,a,r) =
      ((slice f none a r).filter fun i => (f i).2.2.1=t).card := by
  classical
  rw [observations,Multiset.map_map,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter _).card = _
  congr 1
  ext x
  simp [slice,omitAnchor,Function.comp_def,Prod.mk.injEq,eq_comm,and_comm,and_assoc,and_left_comm]

theorem anchor_coeff {α : Type} [Fintype α] (f : α → Stats) (k a r t : ℕ) :
    (observations f).count (k,a,t,r) =
      ((slice f (some k) a r).filter fun i => (f i).2.2.1=t).card := by
  classical
  rw [observations,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter _).card = _
  congr 1
  ext x
  rcases h : f x with ⟨k',a',t',r'⟩
  simp [slice,h,Prod.mk.injEq,eq_comm,and_assoc,and_comm,and_left_comm]

theorem observations_of_slices {α β M : Type} [Fintype α] [Fintype β]
    [DecidableEq M] [Fintype M] (f : α → Stats) (g : β → Stats)
    (L : α → Finset M) (R : β → Finset M)
    (hL : ∀ i, (L i).card=(f i).2.2.1) (hR : ∀ i, (R i).card=(g i).2.2.1)
    (e : ℕ → Equiv.Perm M)
    (counts : ∀ k : Option ℕ, k ≠ some 0 → ∀ a r (E : Finset M),
      ((slice f k a r).filter fun x => E ⊆ L x).card =
      ((slice g k a r).filter fun y => E.map (e a).toEmbedding ⊆ R y).card) :
    observations f = observations g := by
  classical
  let n := Fintype.card M
  have bd {T : Type} (m : T → Finset M) (F : T → Stats) (hF : ∀ i, (m i).card=(F i).2.2.1) (x : T) :
      (F x).2.2.1 ≤ n := by rw [← hF]; exact Finset.card_le_univ _
  have bound {T : Type} [Fintype T] (m : T → Finset M) (F : T → Stats) (hF : ∀ i, (m i).card=(F i).2.2.1) :
      ∀ z∈observations F, z.2.2.1 ≤ n := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz
    exact bd m F hF x
  have pair (k : Option ℕ) (hk : k≠some 0) (a r j : ℕ) :
      (∑ t ∈ Finset.range (n+1),
        ((slice f k a r).filter fun x => (f x).2.2.1=t).card*t.choose j) =
      ∑ t ∈ Finset.range (n+1),
        ((slice g k a r).filter fun y => (g y).2.2.1=t).card*t.choose j := by
    rw [regroup_by_card (slice f k a r) (fun x => (f x).2.2.1) n j (fun x _ => bd L f hL x),
        regroup_by_card (slice g k a r) (fun y => (g y).2.2.1) n j (fun y _ => bd R g hR y)]
    simpa only [hL,hR] using compare_marked (slice f k a r) (slice g k a r) L R (e a) j
      (fun E _ => counts k hk a r E)
  apply exact_marked_fibers _ _ n (bound L f hL) (bound R g hR)
  · intro a r j hj
    simp only [total_coeff]
    exact pair none (by simp) a r j
  · intro k a r j hk hj
    simp only [anchor_coeff]
    exact pair (some k) (by simpa using hk.ne') a r j
#print axioms observations_of_slices
end Vincular
