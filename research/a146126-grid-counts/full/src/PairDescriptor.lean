import paircert.Event
import PairCensus
import HistAtoms
namespace HardinPairEvent
open HistAudit HardinLattice HardinPairMargin HardinSingle Finset

def decode (r : Descriptor) : List ℕ := indices.map fun ij => tag r (5*ij.1.val+ij.2.val)

def describes (d : Descriptor) (r : PairRow) := d.w=r.w ∧ d.h=r.h ∧ decode d=r.keys
instance (d : Descriptor) (r : PairRow) : Decidable (describes d r) := by unfold describes; infer_instance

def score (d : Descriptor) (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ q : Fin 25, (point d q.val).value n f

theorem score_eq (d : Descriptor) (r : PairRow) (h : describes d r) (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ) :
    score d n f = HistFold.eval (polyFun n f) (rowPoly r) := by
  obtain ⟨dw,dh,keys⟩ := h
  rw [rowPoly,polynomial_eval _ hn r.fits.1 r.fits.2,←keys]
  unfold fromTags decode
  rw [List.zipWith_map,List.zipWith_self]
  simp only [indices,List.map_flatten,List.map_ofFn,HistFold.eval,List.sum_flatten,List.sum_ofFn,Function.comp_def]
  unfold score
  rw [←(finProdFinEquiv (m:=5) (n:=5)).sum_comp (fun q => (point d q.val).value n f),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have e : (finProdFinEquiv (i,j)).val=5*i.val+j.val := by simp [finProdFinEquiv,Nat.add_comm]
  have x : (5*i.val+j.val)/5=i.val := by omega
  have y : (5*i.val+j.val)%5=j.val := by omega
  rw [e]
  change (buildAtom d.w d.h (tag d _) (_/5) (_%5)).value n f = _
  rw [x,y,dw,dh,build_value i j hn r.fits.1 r.fits.2]
  rfl

#print axioms score_eq
end HardinPairEvent
