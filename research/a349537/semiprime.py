from pathlib import Path
import json
from nearby import prime
from anchor import tree,chunks

def emit():
    root=Path(__file__).resolve().parent
    data=json.loads((root/'nearby.json').read_text())
    assert not data['survivors']
    ps=[p for p in range(5000,6001) if prime(p)];size=len(ps)
    rows=[[0]*size for _ in ps]
    for p,q,i,j in data['excluded']:
        rows[ps.index(p)][ps.index(q)]=i+(j<<15)
    pages=[sum(x << (30*i) for i,x in enumerate(row)) for row in rows]
    loc=[ps.index(p) if p in ps else 0 for p in range(5000,6001)]
    locbits=sum(c << (7*i) for i,c in enumerate(loc))
    src='''import Anchor
import Collision
namespace Sun349537.Nearby
open OMA.S_oeis_a349537
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
'''
    src+='def primes : List ℕ := ['+','.join(map(str,ps))+']\n'
    src+='private def page (t : ℕ) : ℕ := '+tree(pages,0,size)+'\n'
    src+=f'def loc (k : ℕ) := ({hex(locbits)} >>> (7*k)) % 128\n'
    src+='''
def factor (i : ℕ) := primes[i]?.getD 0
def covers (k : ℕ) := !(@decide (5000+k).Prime (Nat.decidablePrime' _)) ||
  decide (loc k < SIZE ∧ factor (loc k) = 5000+k)
def word (i j : ℕ) := (page i >>> (30*j)) % (2^30)
def a (i j : ℕ) := word i j % 32768
def b (i j : ℕ) := word i j / 32768
def ok (i j : ℕ) := decide (factor j < factor i ∨ factor i * factor j ≤ 30000000 ∨
  (0 < a i j ∧ a i j < b i j ∧ b i j ≤ 26286 ∧
   value (a i j) ≡ value (b i j) [MOD factor i * factor j]))
def row (i : ℕ) := (List.range SIZE).all (ok i)
'''.replace('SIZE',str(size))
    src+=chunks('cover','covers',1001,128)+chunks('rows','row',size,4)
    src+='''
private theorem lookup {p : ℕ} (hp : p.Prime) (lo : 5000 ≤ p) (hi : p ≤ 6000) :
    loc (p-5000) < SIZE ∧ factor (loc (p-5000)) = p := by
  have h := cover_all (p-5000) (by omega)
  have e : 5000+(p-5000) = p := by omega
  simpa [covers,e,hp] using h

theorem excluded {p q : ℕ} (pprime : p.Prime) (qprime : q.Prime)
    (lo : 5000 ≤ p) (order : p ≤ q) (hi : q ≤ 6000) (above : 30000000 < p*q) (n : ℕ) :
    ¬ IsLeast {m | IsAdmissible n m} (p*q) := by
  obtain ⟨ib,ie⟩ := lookup pprime lo (by omega)
  obtain ⟨jb,je⟩ := lookup qprime (by omega) hi
  have h := List.all_eq_true.mp (rows_all _ ib) _ (List.mem_range.mpr jb)
  simp only [ok, decide_eq_true_eq,ie,je] at h
  rcases h with h | h | ⟨apos,hlt,bmax,hit⟩
  · omega
  · omega
  · exact exclude_modulus (p:=29072833) (by omega) apos hlt hit
      (admissible_mono (by omega) Anchor.separates) n

end Sun349537.Nearby
#print axioms Sun349537.Nearby.excluded
'''.replace('SIZE',str(size))
    (root/'Nearby.lean').write_text(src)
if __name__=='__main__':emit()
