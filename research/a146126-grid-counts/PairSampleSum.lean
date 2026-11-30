import PairQuadrature

namespace HardinPairMargin
open HardinSingle HardinLattice Finset

def samplePair (n r wx wy : ℕ) (a b : Animal) : List HistFold.Term :=
  (samples n r wx).flatMap fun x => (samples n r wy).map fun y =>
    let u := relEntry r a (x.1,y.1)
    let v := relEntry r b (x.1,y.1)
    (u.1+v.1, (x.2*y.2 : ℕ)*u.2*v.2)

theorem samplePair_eq {n r wx wy} {a b : Animal} (bx : exactBox (a ∪ b) wx wy)
    (nx : wx+5 ≤ n) (ny : wy+5 ≤ n) (rx : wx+5 ≤ r) (ry : wy+5 ≤ r) (f : ℕ → ℤ) :
    HistFold.eval f (samplePair n r wx wy a b) =
      ∑ x ∈ range n, ∑ y ∈ range n, valueAt n a b x y f := by
  rw [jointQuadrature bx nx ny rx ry]
  simp only [HistFold.eval,samplePair,List.flatMap_def,List.map_flatten,List.sum_flatten,
    samples_index,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply sum_congr rfl; intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro j _
  simp [valueAt,pairValue,mul_assoc]

#print axioms samplePair_eq
end HardinPairMargin
