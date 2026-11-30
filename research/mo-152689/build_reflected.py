from fractions import Fraction
from itertools import combinations
from pathlib import Path

def evidence(w):
    sums=[0]
    for j in w:
        sums.append(sums[-1]+j)
    hits={}
    for k in range(1,len(w)+1):
        for i in range(len(w)-k+1):
            hits.setdefault(Fraction(sums[i+k]-sums[i],k),(i,k))
    for a,b in combinations(sorted(hits),2):
        if 2*b-a in hits and 3*b-2*a in hits:
            return '.witness '+' '.join('⟨%d,%d⟩'%hits[x] for x in (a,b,2*b-a,3*b-2*a))
    if len(w)==11:
        assert len(set(w))==1
        return '.constant'
    return '.branch '+' '.join('('+evidence(w+(j,))+')' for j in range(3))

p=Path(__file__).resolve().parent
out=['import Reflected','import LocalWindow','namespace SquareAverages.Certificate']
for i in range(3):
    out+=[f'private def c{i} : Tree := '+evidence((i,)),f'private theorem checked{i} : ok c{i} [{i}] = true := by\n  set_option maxRecDepth 4096 in\n  set_option maxHeartbeats 5000000 in\n  decide +kernel']
out+=['private def cert : Tree := .branch c0 c1 c2','private theorem checked : ok cert [] = true := by\n  change (true && (ok c0 [0] && ok c1 [1] && ok c2 [2])) = true\n  rw [checked0,checked1,checked2]\n  rfl']
out+=['''
theorem constant_of_ternary_window {a : ℕ → ℤ} (good : Good 11 a) (s : ℕ) (A D : ℤ)
    (v : ∀ i < 11, ∃ d : Fin 3, a (s+i) = A + (d.val:ℤ)*D) (n : ℕ) : a n = a 0 := by
  let b := fun i => a (s+i)
  have gb : Good 11 b := by
    intro j k hk hK
    simpa [b, Nat.add_assoc] using good (s+j) k hk hK
  have flat := sound cert gb v [] checked (by intro i hi; simp at hi)
  apply constant_of_one_binary_window good _ n
  exact ⟨s,b 0,b 0,fun i hi => Or.inl (flat i hi)⟩

#print axioms constant_of_ternary_window
end SquareAverages.Certificate''']
(p/'TernaryCompact.lean').write_text('\n\n'.join(out)+'\n')
