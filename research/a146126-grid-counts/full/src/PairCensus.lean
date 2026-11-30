import PairEnumeration
import PairPolynomial
namespace HardinPairMargin
open Finset HardinLattice HardinSingle HardinPairCodes HardinGrow

structure OffsetRow (s t : Animal) where
  d : P
  row : PairRow
  matchesShapes : let a := shift (-lowCorner d) s; let b := shift (d-lowCorner d) t
                  (row.a=a ∧ row.b=b) ∨ (row.a=b ∧ row.b=a)

def rowPoly (r : PairRow) := polynomial r.w r.h r.keys

theorem sample_comm (n w h : ℕ) (a b : Animal) (f : ℕ → ℤ) :
    HistFold.eval f (samplePair n 13 w h a b) = HistFold.eval f (samplePair n 13 w h b a) := by
  have swap : samplePair n 13 w h a b = samplePair n 13 w h b a := by
    unfold samplePair
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x _
    apply List.map_congr_left
    intro y _
    simp only [Prod.mk.injEq]
    exact ⟨add_comm ..,mul_right_comm ..⟩
  rw [swap]

theorem has_point {s : Animal} (h : s ∈ smallTemplates) : ∃ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  obtain ⟨ne,cr⟩ := template_properties ((template_small_iff s).mp h).1
  obtain ⟨p,hp⟩ := ne
  exact ⟨p,hp,by simpa only [cr,Prod.fst_zero,Prod.snd_zero] using corner_min hp⟩

theorem rowSum {n : ℕ} (hn : 13 ≤ n) {s t : Animal} (hs : s ∈ smallTemplates)
    (ht : t ∈ smallTemplates) (e : OffsetRow s t) (f : ℕ → ℤ) :
    (∑ z ∈ boardPairs n e.d, pairValue f (relEntry n s z.1) (relEntry n t z.2)) =
    HistFold.eval (polyFun n f) (rowPoly e.row) := by
  rw [rowPoly,polynomial_row e.row hn]
  have one := @sample_displacement n 13 e.row.w e.row.h s t e.d f (has_point hs) (has_point ht)
  obtain ⟨hw,hh⟩ := e.row.fits
  rcases e.matchesShapes with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
    exact one (a ▸ b ▸ e.row.box) (by omega) (by omega) hw hh
  · rw [a,b,sample_comm]
    apply one _ (by omega) (by omega) hw hh
    simpa only [a,b,union_comm] using e.row.box

structure PairClass (s t : Animal) where
  entries : List (OffsetRow s t)
  noDuplicates : (entries.map OffsetRow.d).Nodup
  covers : (entries.map OffsetRow.d).toFinset = offsets s t

theorem classSum {n : ℕ} (hn : 13 ≤ n) {s t : Animal} (hs : s ∈ smallTemplates)
    (ht : t ∈ smallTemplates) (cl : PairClass s t) (f : ℕ → ℤ) :
    fixed n s t f = (cl.entries.map fun e => HistFold.eval (polyFun n f) (rowPoly e.row)).sum := by
  rw [fixed,←cl.covers,List.sum_toFinset _ cl.noDuplicates,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact rowSum hn hs ht e f

#print axioms classSum
end HardinPairMargin
