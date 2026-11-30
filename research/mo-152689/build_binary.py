from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
out=['import Periodic','namespace SquareAverages','']
seen={}
def rec(w):
    idx=''.join(map(str,w))
    if idx in seen:return
    sums=[0]
    for v in w:sums.append(sums[-1]+v)
    hits={}
    for k in range(1,len(w)+1):
        for i in range(len(w)-k+1):hits.setdefault(F(sums[i+k]-sums[i],k),(i,k))
    witness=next(((a,b,2*b-a,3*b-2*a) for a,b in combinations(sorted(hits),2) if 2*b-a in hits and 3*b-2*a in hits),None)
    if witness is None:
        assert len(w)<11
        rec(w+(0,));rec(w+(1,))
    args=' '.join(f'(h{i} : a {i} = {"A" if not bit else "B"})' for i,bit in enumerate(w))
    out.append(f'private theorem bit{idx} (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) {args} : A = B := by')
    if witness:
        for j,x in enumerate(witness):
            i,k=hits[x]
            out.append(f'  obtain ⟨r{j}, eq{j}⟩ := good {i} {k} (by decide) (by decide)')
            out.append(f'  norm_num [Finset.sum_range_succ, '+', '.join(f'h{s}' for s in range(i,i+k))+f'] at eq{j}')
        out.extend(['  have hfirst : r0^2+r2^2=2*r1^2 := by omega','  have hsecond : r1^2+r3^2=2*r2^2 := by omega','  have := four r0 r1 r2 r3 hfirst hsecond','  omega'])
    else:
        pars=' '.join(f'h{i}' for i in range(len(w)))
        out.extend([f'  rcases vals {len(w)} with ha | hb',f'  · exact bit{idx}0 four a A B good vals {pars} ha',f'  · exact bit{idx}1 four a A B good vals {pars} hb'])
    out.append('')
    seen[idx]=True
rec((0,1))
out+=['theorem binary_constant (four : FermatFour) {a : ℕ → ℤ} (good : Good 11 a)',
'    (A B : ℤ) (vals : ∀ i, a i = A ∨ a i = B) (n : ℕ) : a n = a 0 := by',
'  have step (i : ℕ) : a i = a (i+1) := by',
'    let b := fun j => a (i+j)',
'    have gb : Good 11 b := by',
'      intro j k hk hK','      simpa [b, Nat.add_assoc] using good (i+j) k hk hK',
'    rcases vals i with s | s <;> rcases vals (i+1) with t | t',
'    · exact s.trans t.symm','    · have e := bit01 four b A B gb (fun j => vals (i+j)) (by simpa [b] using s) t','      exact s.trans (e.trans t.symm)',
'    · have e := bit01 four b B A gb (fun j => (vals (i+j)).symm) (by simpa [b] using s) t','      exact s.trans (e.trans t.symm)',
'    · exact s.trans t.symm','  induction n with','  | zero => rfl','  | succ n ih => exact (step n).symm.trans ih',
'#print axioms binary_constant','end SquareAverages']
Path(__file__).with_name('Binary.lean').write_text('\n'.join(out)+'\n')
print(len(seen),'prefixes')
