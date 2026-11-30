import HistFive
namespace HardinSingle
open Finset HardinLattice HardinGrow

def termAt (f : ℕ→ℤ) (t : HistFold.Term) : ℤ := t.2 * f t.1

theorem sampleHist_stats (n r wx wy : ℕ) (s : Animal) (f : ℕ → ℤ) :
    HistFold.eval f (sampleHist n r wx wy s) =
      ∑ i : Fin 5, (sampleCount n wx i : ℤ) *
        ∑ j : Fin 5, (sampleCount n wy j : ℤ) *
          termAt f (relEntry r s (samplePos r wx i,samplePos r wy j)) := by
  simp only [HistFold.eval,sampleHist,List.flatMap_def,List.map_flatten,List.sum_flatten,
    samples_index,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp [termAt,mul_assoc]

theorem stats_eq_ranges (n : ℕ) (s : Animal) (f : ℕ → ℤ) :
    HistFold.eval f (shapeHist n s) =
      ∑ x ∈ range n, ∑ y ∈ range n, termAt f (relEntry n s (x,y)) := by
  rw [shapeHist,HistFold.eval_tally]
  simp only [HistFold.eval,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,Function.comp_def]
  rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range n, termAt f (relEntry n s (x,y))) n]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun y => termAt f (relEntry n s (i.val,y))) n]
  apply sum_congr rfl
  intro j _
  exact (congrArg (termAt f) (relEntry_eq s ((i,j) : Cell n))).symm

theorem sample_correct (n r wx wy : ℕ) (s : Animal) (bx : exactBox s wx wy)
    (nx : wx+5 ≤ n) (ny : wy+5 ≤ n) (rx : wx+5 ≤ r) (ry : wy+5 ≤ r) (f : ℕ → ℤ) :
    HistFold.eval f (sampleHist n r wx wy s) = HistFold.eval f (shapeHist n s) := by
  rw [sampleHist_stats,stats_eq_ranges]
  let g := fun x y : ℕ => termAt f (relEntry n s (x,y))
  change _ = ∑ x ∈ range n, ∑ y ∈ range n, g x y
  have off {x y : ℕ} (h : n ≤ x+wx ∨ n ≤ y+wy) : g x y = 0 := by
    simp [g,termAt,offbox bx h]
  have mx {w i : ℕ} (a : 2 ≤ i) (b : i+w+3 ≤ n) : margin n w i=margin n w 2 := by
    unfold margin
    simp only [Prod.mk.injEq]
    omega
  have step_x (i : ℕ) (a : 2 ≤ i) (b : i+wx+3 ≤ n) :
      (∑ y ∈ range n, g i y) = ∑ y ∈ range n, g 2 y := by
    apply sum_congr rfl
    intro j _
    by_cases h : j+wy < n
    · exact congrArg (termAt f) (relEntry_same bx.1 (by omega) (by omega) (by omega) h
        (by omega) h (mx a b) rfl)
    · rw [off (Or.inr (by omega)),off (Or.inr (by omega))]
  rw [quadrature nx _ (fun i hi _ => sum_eq_zero (fun _ _ => off (Or.inl (by omega)))) step_x]
  apply sum_congr rfl
  intro i _
  simp only [nsmul_eq_mul]
  congr 1
  let x := samplePos n wx i
  have hx : x+wx < n := pos_fit nx i
  have step_y (j : ℕ) (a : 2 ≤ j) (b : j+wy+3 ≤ n) : g x j=g x 2 :=
    congrArg (termAt f) (relEntry_same bx.1 (by omega) (by omega) hx (by omega)
      hx (by omega) rfl (mx a b))
  rw [quadrature ny (g x) (fun j hj _ => off (Or.inr (by omega))) step_y]
  apply sum_congr rfl
  intro j _
  simp only [nsmul_eq_mul]
  congr 1
  apply congrArg (termAt f)
  exact relEntry_same bx.1 (by omega) (by omega) (pos_fit rx i) (pos_fit ry j)
    (pos_fit nx i) (pos_fit ny j) (pos_margin rx nx i) (pos_margin ry ny j)

end HardinSingle
#print axioms HardinSingle.sample_correct
