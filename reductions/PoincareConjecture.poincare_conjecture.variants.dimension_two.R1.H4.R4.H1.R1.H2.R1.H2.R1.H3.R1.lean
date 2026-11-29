import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Three cases for a reduced signed polygon

A shortest matched chord either joins neighboring positions or crosses another chord.
For a boundary word with at most two copies of each edge, this gives the three
geometric cases below after adjacent inverse edges have been cancelled.
-/

open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1

/-- Pairing the edges of a polygon either pairs two consecutive edges or gives two pairs
whose ends strictly alternate. Order refers to the chosen linearization of its boundary. -/
theorem neighbor_or_crossing {n : ℕ} (hn : 0 < n) (mate : Fin n → Fin n)
    (invol : Function.Involutive mate) (free : ∀ i, mate i ≠ i) :
    (∃ i : Fin n, (mate i).val = i.val + 1) ∨
    ∃ i k : Fin n, i < k ∧ k < mate i ∧ mate i < mate k := by
  classical
  let z : Fin n := ⟨0, hn⟩
  have hz : z < mate z := by
    have hne := free z
    change 0 < (mate z).val
    by_contra! h
    exact hne (Fin.ext (show (mate z).val = 0 by omega))
  let Gap (d : ℕ) := ∃ i : Fin n, i < mate i ∧ (mate i).val - i.val = d
  have hex : ∃ d, Gap d := ⟨_, z, hz, rfl⟩
  obtain ⟨i, hi, hd⟩ := Nat.find_spec hex
  have hui : i.val < (mate i).val := hi
  by_cases ha : (mate i).val = i.val + 1
  · exact Or.inl ⟨i, ha⟩
  let k : Fin n := ⟨i.val + 1, by have := (mate i).isLt; omega⟩
  have hik : i < k := by change i.val < i.val + 1; omega
  have hki : k < mate i := by change i.val + 1 < (mate i).val; omega
  have hneq_i : mate k ≠ i := by
    intro h
    have h' : k = mate i := by simpa only [invol k] using congrArg mate h
    exact (ne_of_lt hki) h'
  have hneq_m : mate k ≠ mate i := fun h => (ne_of_lt hik) (invol.injective h).symm
  rcases lt_trichotomy (mate k) i with hleft | heq | hright
  · exact Or.inr ⟨mate k, i, hleft, (invol k).symm ▸ hik, (invol k).symm ▸ hki⟩
  · exact (hneq_i heq).elim
  rcases lt_trichotomy (mate k) (mate i) with hinner | heq | houter
  · have hkr : k < mate k := by
      have hh : i.val < (mate k).val := hright
      have hk : (mate k).val ≠ i.val + 1 := fun h => free k (Fin.ext h)
      change i.val + 1 < (mate k).val
      omega
    have hmin := Nat.find_min' hex (show Gap ((mate k).val - k.val) from ⟨k,hkr,rfl⟩)
    have hbound : (mate k).val < (mate i).val := hinner
    change Nat.find hex ≤ (mate k).val - (i.val + 1) at hmin
    omega
  · exact (hneq_m heq).elim
  · exact Or.inr ⟨i,k,hik,hki,houter⟩

/-- When every label occurs exactly twice, a word with no adjacent inverse pair has
either a repeated label with matching signs or two distinct, interlacing labels. -/
theorem alternatives_of_paired_word (w : List (ℕ × Bool)) (hn : 0 < w.length)
    (paired : ∀ i : Fin w.length, ∃! j : Fin w.length, j ≠ i ∧ (w.get j).1 = (w.get i).1) :
    (∃ i j : Fin w.length, j.val = i.val + 1 ∧ (w.get j).1 = (w.get i).1 ∧
      (w.get j).2 = !(w.get i).2) ∨
    (∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j) ∨
    (∃ i k j l : Fin w.length, i < k ∧ k < j ∧ j < l ∧
      (w.get i).1 = (w.get j).1 ∧ (w.get k).1 = (w.get l).1 ∧
      (w.get i).1 ≠ (w.get k).1) := by
  classical
  let mate (i : Fin w.length) := Classical.choose (paired i).exists
  have spec (i : Fin w.length) : mate i ≠ i ∧ (w.get (mate i)).1 = (w.get i).1 :=
    Classical.choose_spec (paired i).exists
  have invol : Function.Involutive mate := fun i =>
    (paired (mate i)).unique (spec (mate i)) ⟨(spec i).1.symm, (spec i).2.symm⟩
  rcases neighbor_or_crossing hn mate invol (fun i => (spec i).1) with ⟨i, hi⟩ | ⟨i,k,hik,hki,hm⟩
  · by_cases h : (w.get (mate i)).2 = (w.get i).2
    · exact Or.inr (Or.inl ⟨mate i,i,(spec i).1,Prod.ext (spec i).2 h⟩)
    · refine Or.inl ⟨i,mate i,hi,(spec i).2,?_⟩
      cases hi' : (w.get i).2 <;> cases hj' : (w.get (mate i)).2 <;> simp_all
  · refine Or.inr (Or.inr ⟨i,k,mate i,mate k,hik,hki,hm,(spec i).2.symm,(spec k).2.symm,?_⟩)
    intro he
    have h := (paired i).unique (spec i) ⟨(ne_of_lt hik).symm,he.symm⟩
    exact (ne_of_lt hki) h.symm

private theorem positions_count (w : List (ℕ × Bool)) (e : ℕ) :
    (Finset.univ.filter (fun i : Fin w.length => (w.get i).1 = e)).card =
      (w.filter (fun a => a.1 == e)).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    calc
      _ = _ := Fin.card_filter_univ_succ (n := w.length) (fun i => ((a :: w).get i).1 = e)
      _ = _ := by
        change (if a.1 = e then (Finset.univ.filter (fun i : Fin w.length => (w.get i).1 = e)).card + 1
          else (Finset.univ.filter (fun i : Fin w.length => (w.get i).1 = e)).card) = _
        rw [ih]
        by_cases h : a.1 = e <;> simp [h]

private theorem neighbors_split (w : List (ℕ × Bool)) (i j : Fin w.length)
    (hj : j.val = i.val + 1) (he : (w.get j).1 = (w.get i).1)
    (hs : (w.get j).2 = !(w.get i).2) :
    ∃ l r e b, w = l ++ (e,b) :: (e,!b) :: r := by
  refine ⟨w.take i.val,w.drop (j.val+1),(w.get i).1,(w.get i).2,?_⟩
  have h := (List.take_append_drop i.val w).symm
  rw [List.drop_eq_getElem_cons i.isLt, ← hj, List.drop_eq_getElem_cons j.isLt] at h
  have hletter : w.get j = ((w.get i).1,!(w.get i).2) := Prod.ext he hs
  simpa only [← List.get_eq_getElem, hletter, Prod.mk.eta] using h

theorem bounded_word_cases (w : List (ℕ × Bool)) (hw : w ≠ [])
    (cap : ∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2)
    (reduced : ∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) :
    (∃ i : Fin w.length, ∀ j : Fin w.length, (w.get j).1 = (w.get i).1 → j = i) ∨
    (∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j) ∨
    (∃ i k j l : Fin w.length, i < k ∧ k < j ∧ j < l ∧
      (w.get i).1 = (w.get j).1 ∧ (w.get k).1 = (w.get l).1 ∧
      (w.get i).1 ≠ (w.get k).1) := by
  classical
  by_cases hole : ∃ i : Fin w.length, ∀ j : Fin w.length, (w.get j).1 = (w.get i).1 → j = i
  · exact Or.inl hole
  push Not at hole
  have paired (i : Fin w.length) : ∃! j : Fin w.length, j ≠ i ∧ (w.get j).1 = (w.get i).1 := by
    obtain ⟨j,hj,hji⟩ := hole i
    refine ⟨j,⟨hji,hj⟩,?_⟩
    rintro k ⟨hki,hk⟩
    by_contra hkj
    let S := Finset.univ.filter (fun a : Fin w.length => (w.get a).1 = (w.get i).1)
    have hsub : ({i,j,k} : Finset (Fin w.length)) ⊆ S := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp_all [S]
    have hsize := Finset.card_le_card hsub
    have hthree : ({i,j,k} : Finset (Fin w.length)).card = 3 := by simp [Ne.symm hji,Ne.symm hki,Ne.symm hkj]
    have htwo : S.card ≤ 2 := (positions_count w (w.get i).1).trans_le (cap _)
    omega
  rcases alternatives_of_paired_word w (List.length_pos_iff.mpr hw) paired with ⟨i,j,h,he,hs⟩ | out
  · obtain ⟨l,r,e,b,h⟩ := neighbors_split w i j h he hs
    exact (reduced l r e b h).elim
  · exact Or.inr out

/-- The polygon has an unpaired boundary edge. -/
def H1 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    (∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) →
    (∃ i : Fin w.length, ∀ j : Fin w.length, (w.get j).1 = (w.get i).1 → j = i) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))

/-- Two copies of an edge are traversed in the same direction. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    (∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) →
    (∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))

/-- Two different edge identifications alternate in the boundary order. -/
def H3 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    (∀ (l r : List (ℕ × Bool)) (e : ℕ) (b : Bool), w ≠ l ++ (e,b) :: (e,!b) :: r) →
    (∃ i k j l : Fin w.length, i < k ∧ k < j ∧ j < l ∧
      (w.get i).1 = (w.get j).1 ∧ (w.get k).1 = (w.get l).1 ∧ (w.get i).1 ≠ (w.get k).1) →
    Nonempty (Q w ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (Q w ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1.H3 := by
  intro unpaired twisted interlaced w hw cap reduced
  rcases bounded_word_cases w hw cap reduced with hu | ht | hi
  · exact unpaired w hw cap reduced hu
  · exact twisted w hw cap reduced ht
  · exact interlaced w hw cap reduced hi

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R1_H3_R1
