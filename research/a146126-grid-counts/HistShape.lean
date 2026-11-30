import HistSingle

/-! Independent per-template certificates for the single-placement contribution. -/
open Finset HardinGrow HardinLattice GridBoardCoefficient GridPacked
namespace HardinSingle

/-- A zero coefficient excludes placements that run off the grid or isolate an empty cell. -/
def entry (n : ℕ) (s : Animal) (a : Cell n) : HistFold.Term :=
  let b := place s a
  if b.card=s.card ∧ zerosOK b then (key b,1) else (0,0)

def shapeHist (n : ℕ) (s : Animal) : List HistFold.Term :=
  HistFold.tally (List.ofFn fun a : Fin n =>
    List.ofFn fun b : Fin n => entry n s (a,b)).flatten

theorem val_shapeHist (n : ℕ) (s : Animal) (f : ℕ → ℤ) :
    HistFold.eval f (shapeHist n s) =
      ∑ a : Cell n, if (place s a).card=s.card ∧ zerosOK (place s a)
        then f (pack (weight (place s a))) else 0 := by
  rw [shapeHist,HistFold.eval_tally,Fintype.sum_prod_type]
  unfold HistFold.eval
  simp only [List.map_flatten,List.map_ofFn,List.sum_flatten,List.map_map,Function.comp_def]
  simp only [List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (place s (i,j)).card=s.card ∧ zerosOK (place s (i,j)) <;>
    simp [entry,h,key_eq]

theorem sum_shapeHist {n} (hn : 2 ≤ n) (f : ℕ → ℤ) :
    (∑ s ∈ templates, HistFold.eval f (shapeHist n s)) = ∑ b ∈ allGood n, f (pack (weight b)) := by
  have e : allGood n = usable n := by ext b; rw [mem_allGood hn,mem_usable hn]
  rw [e,sum_templates]
  simp only [val_shapeHist]

end HardinSingle
#print axioms HardinSingle.sum_shapeHist
