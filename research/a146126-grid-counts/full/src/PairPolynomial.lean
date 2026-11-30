import PairSignature
import HistPoly
namespace HardinPairMargin
open HardinLattice HardinSingle

def pairTag (u v : HistFold.Term) := if u.2=0 ∨ v.2=0 then 0 else u.1+v.1+1

theorem pair_tags_eq (n w h : ℕ) (a b : Animal) (f : ℕ → ℤ) :
    HistFold.eval f (fromTags n w h (signature w h a b)) =
    HistFold.eval f (samplePair n 13 w h a b) := by
  have sig : signature w h a b = indices.map (fun ij => pairTag (probe 13 w h a ij) (probe 13 w h b ij)) := rfl
  have samples' : samplePair n 13 w h a b = indices.map (fun ij =>
    let u := probe 13 w h a ij
    let v := probe 13 w h b ij
    (u.1+v.1,(sampleCount n w ij.1*sampleCount n h ij.2 : ℕ)*u.2*v.2)) := rfl
  rw [fromTags,sig,samples',List.zipWith_map,List.zipWith_self]
  simp only [HistFold.eval,List.map_map]
  congr 1
  apply List.map_congr_left
  intro ij _
  simp only [Function.comp_apply,probe,relEntry]
  split <;> split <;> simp [pairTag,termOf]

theorem polynomial_row (r : PairRow) {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) :
    HistFold.eval (polyFun n f) (polynomial r.w r.h r.keys) =
    HistFold.eval f (samplePair n 13 r.w r.h r.a r.b) := by
  rw [polynomial_eval _ hn r.fits.1 r.fits.2,←r.checked,pair_tags_eq]

#print axioms polynomial_row
end HardinPairMargin
