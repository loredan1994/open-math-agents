import HistSignature
import HistBoxSum

/-! Reusing each of 25 certified geometric signatures at any larger board width. -/
namespace HardinSingle
open HardinLattice

def indices : List (Fin 5 × Fin 5) :=
  (List.ofFn fun i : Fin 5 => List.ofFn fun j : Fin 5 => (i,j)).flatten

def termOf (k c : ℕ) : HistFold.Term := if k=0 then (0,0) else (k-1,c)
def tag (t : HistFold.Term) : ℕ := if t.2=0 then 0 else t.1+1

def fromTags (n wx wy : ℕ) (ks : List ℕ) : List HistFold.Term :=
  List.zipWith termOf ks (indices.map fun ⟨i,j⟩ => sampleCount n wx i*sampleCount n wy j)

def probe (r wx wy : ℕ) (s : Animal) (v : Fin 5 × Fin 5) : HistFold.Term :=
  relEntry r s (samplePos r wx v.1,samplePos r wy v.2)

theorem signature_indices (wx wy : ℕ) (s : Animal) :
    signature wx wy s=indices.map (fun ij => tag (probe 13 wx wy s ij)) := by rfl

theorem sample_indices (n r wx wy : ℕ) (s : Animal) :
    sampleHist n r wx wy s = indices.map (fun ij =>
       let t := probe r wx wy s ij
       (t.1,(sampleCount n wx ij.1*sampleCount n wy ij.2 : ℕ) * t.2)) := by rfl

theorem tag_probe (r wx wy : ℕ) (s : Animal) (ij : Fin 5 × Fin 5) (c : ℕ) :
    termOf (tag (probe r wx wy s ij)) c =
      ((probe r wx wy s ij).1,(c : ℤ)*(probe r wx wy s ij).2) := by
  unfold probe relEntry
  split <;> simp [termOf,tag]

theorem fromTags_correct (n wx wy : ℕ) (s : Animal) :
    fromTags n wx wy (signature wx wy s) = sampleHist n 13 wx wy s := by
  rw [fromTags,signature_indices,sample_indices,List.zipWith_map,List.zipWith_self]
  apply List.map_congr_left
  intro ij _
  exact tag_probe _ _ _ _ _ _

end HardinSingle
#print axioms HardinSingle.fromTags_correct
