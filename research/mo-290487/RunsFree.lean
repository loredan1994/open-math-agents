import RunsPrefix
import RecordTranspose

namespace Vincular.Runs
open OMA.S_mo_290487

def freeWord (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) : Word :=
  List.ofFn (fun i => A.orderEmbOfFin rfl (π i))

theorem freeWord_perm (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) :
    (freeWord A π).Perm A.sort := by
  have h := π.ofFn_comp_perm (A.orderEmbOfFin rfl)
  change (freeWord A π).Perm _ at h
  have eq : List.ofFn (A.orderEmbOfFin rfl) = A.sort := by
    apply List.ext_getElem (by simp)
    intros; simp [Finset.orderEmbOfFin_apply]
  rwa [eq] at h

@[simp] theorem freeWord_entry (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) (i : Fin A.card) :
    entry (freeWord A π) i.val = A.orderEmbOfFin rfl (π i) := by simp [freeWord,entry,i.isLt]

noncomputable def freeWordEquiv (A : Finset ℕ) :
    Equiv.Perm (Fin A.card) ≃ {w : Word // w.Perm A.sort} := by
  apply Equiv.ofBijective (fun π => ⟨freeWord A π,freeWord_perm A π⟩)
  constructor
  · intro π ρ eq
    apply Equiv.ext
    intro i
    apply (A.orderEmbOfFin rfl).injective
    have ee : entry (freeWord A π) i.val = entry (freeWord A ρ) i.val :=
      congrArg (fun (s : {w : Word // w.Perm A.sort}) => entry s.val i.val) eq
    rwa [freeWord_entry,freeWord_entry] at ee
  · intro w
    have len : w.val.length=A.card := by simpa using w.property.length_eq
    have hn : w.val.Nodup := w.property.nodup_iff.mpr (A.sort_nodup _)
    have hm (i : Fin A.card) : entry w.val i.val ∈ A := by
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hr : entry w.val i.val ∈ w.val := get_entry hi ▸ List.getElem_mem hi
      exact (Finset.mem_sort _).mp (w.property.mem_iff.mp hr)
    let f (i : Fin A.card) := (A.orderIsoOfFin rfl).symm ⟨entry w.val i.val,hm i⟩
    have fi : Function.Injective f := by
      intro i j eq
      have ij := congrArg Subtype.val ((A.orderIsoOfFin rfl).symm.injective eq)
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hj : j.val<w.val.length := by rw [len]; exact j.isLt
      apply Fin.ext
      exact (idx_entry hn hi).symm.trans ((congrArg (List.idxOf · w.val) ij).trans (idx_entry hn hj))
    let π := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi)
    refine ⟨π,Subtype.ext ?_⟩
    apply List.ext_getElem (by simp [freeWord,len])
    intro i hi hj
    have il : i<A.card := by omega
    change (freeWord A π)[i]=_
    simp only [freeWord,List.getElem_ofFn]
    change A.orderEmbOfFin rfl (f ⟨i,il⟩)=_
    rw [←Finset.coe_orderIsoOfFin_apply]
    simp [f,get_entry hj]

@[simp] theorem freeWordEquiv_val (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) :
    (freeWordEquiv A π).val=freeWord A π := rfl

theorem rank_cut (A : Finset ℕ) (i : Fin A.card) (a : ℕ) :
    A.orderEmbOfFin rfl i < a ↔ i.val < (A.filter (·<a)).card := by
  let cut := Finset.univ.filter (fun j : Fin A.card => A.orderEmbOfFin rfl j < a)
  have eq : cut.card=(A.filter (·<a)).card := by
    have hm := congrArg (fun S : Finset ℕ => (S.filter (·<a)).card) (A.map_orderEmbOfFin_univ rfl)
    rw [Finset.filter_map,Finset.card_map] at hm
    convert hm using 1
    congr 1
  rw [←eq]
  constructor
  · intro h
    have sub : Finset.Iic i ⊆ cut := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨by simp,lt_of_le_of_lt ((A.orderEmbOfFin rfl).monotone (Finset.mem_Iic.mp hj)) h⟩
    have hc := Finset.card_le_card sub
    simpa using hc
  · intro h
    by_contra! neg
    have sub : cut ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      apply (A.orderEmbOfFin rfl).lt_iff_lt.mp
      exact lt_of_lt_of_le (Finset.mem_filter.mp hj).2 neg
    have hc := Finset.card_le_card sub
    simp at hc
    omega

theorem below_freeWord (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) (a : ℕ) :
    below a (freeWord A π) = (leftRecSet π (A.filter (·<a)).card).card := by
  let w := freeWord A π
  have wl : w.length=A.card := by simp [w,freeWord]
  have hmin (i : Fin A.card) : leftMin w i.val=true ↔ ∀ j < i, π i<π j := by
    simp only [leftMin,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    constructor
    · intro h j hj
      have hj' := h j.val hj
      simpa [w] using hj'
    · intro h j hj
      let z : Fin A.card := ⟨j,lt_trans hj i.isLt⟩
      have t := (A.orderEmbOfFin rfl).strictMono (h z hj)
      simpa [w,←freeWord_entry] using t
  rw [← minPositions_eq_below]
  unfold minPositions
  have rge : positions (freeWord A π) = (List.finRange A.card).map Fin.val := by simp [positions,freeWord]
  rw [rge,List.filter_map,List.length_map,← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  apply congrArg Finset.card
  ext i
  simp only [leftRecSet,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,
    Bool.and_eq_true,decide_eq_true_eq,freeWord_entry,rank_cut]
  exact (and_comm.trans (and_congr_right (fun _ => hmin i)))

end Vincular.Runs
