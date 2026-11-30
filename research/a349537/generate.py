from records import records
from pathlib import Path

rec, rows = records(128)
rec = [(4,2)]+rec
codes = [0]*1778
for m,i,j,p in rows:
    rid = next(r for r,(v,b) in enumerate(rec) if v==p)
    codes[m] = i + 256*(j+256*rid)
def tree(words,lo,hi):
    if hi-lo==1: return hex(words[lo])
    mid=(lo+hi)//2
    return f'(if t < {mid} then {tree(words,lo,mid)} else {tree(words,mid,hi)})'
pages=[sum(c << (24*j) for j,c in enumerate(codes[i:i+32])) for i in range(0,len(codes),32)]
src=Path(__file__).with_name('Collision.lean').read_text()+'''
set_option Elab.async false
namespace Sun349537.Prefix
open OMA.S_oeis_a349537
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def residues (m b : ℕ) : List ℕ := (List.range b).map (fun i => value (i+1) % m)
def separated (m b : ℕ) : Bool := decide (0 < m ∧ (residues m b).Nodup)
theorem sep_sound {m b : ℕ} (h : separated m b = true) : IsAdmissible b m := by
  simp only [separated, decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  intro i j hi hij hj he
  have li : i-1 < (residues m b).length := by simp [residues]; omega
  have lj : j-1 < (residues m b).length := by simp [residues]; omega
  have ie : i-1+1 = i := by omega
  have je : j-1+1 = j := by omega
  have eq : (residues m b)[i-1] = (residues m b)[j-1] := by
    simpa [residues,ie,je,value,Nat.ModEq] using he
  have same := (h.2.getElem_inj_iff.mp eq)
  omega
'''
src+='def anchors : List (ℕ × ℕ) := ['+','.join(f'({p},{b})' for p,b in rec)+']\n'
src+='private def page (t : ℕ) : ℕ := '+tree(pages,0,len(pages))+'\n'
src+='''
def ticket (m : ℕ) : ℕ := (page (m/32) >>> (24*(m%32))) % 16777216
def anchor (m : ℕ) : ℕ × ℕ := anchors[(ticket m)/65536]?.getD (0,0)
def leftIdx (m : ℕ) : ℕ := ticket m % 256
def rightIdx (m : ℕ) : ℕ := (ticket m / 256) % 256
def quickPrime (m : ℕ) : Bool := @decide m.Prime (Nat.decidablePrime' m)
def good (m : ℕ) : Bool := decide (m ≤ 4) || quickPrime m || decide
  ((anchor m) ∈ anchors ∧ (anchor m).1 < m ∧ 0 < leftIdx m ∧ leftIdx m < rightIdx m ∧
    rightIdx m - 1 ≤ (anchor m).2 ∧ value (leftIdx m) ≡ value (rightIdx m) [MOD m])
'''
for idx,lo in enumerate(range(0,1778,32)):
    hi=min(lo+32,1778)
    src+=f'private theorem g{idx} : ((List.range {hi-lo}).all (fun z => good ({lo}+z))) = true := by decide +kernel\n'
src+='private theorem good_at (m : ℕ) (hm : m < 1778) : good m = true := by\n'
def dispatch(lo,hi,indent):
    pad=' '*indent
    if hi-lo==1:
        return pad+f'have h := List.all_eq_true.mp g{lo} (m-{32*lo}) (List.mem_range.mpr (by omega))\n'+pad+f'rwa [show {32*lo} + (m-{32*lo}) = m by omega] at h\n'
    mid=(lo+hi)//2
    return pad+f'by_cases hh{mid} : m < {32*mid}\n'+pad+'·\n'+dispatch(lo,mid,indent+2)+pad+'·\n'+dispatch(mid,hi,indent+2)
src+=dispatch(0,len(pages),2)
src+='''
private theorem anchors_ok : anchors.all (fun a => separated a.1 a.2) = true := by decide +kernel
theorem bounded {n m : ℕ} (hn : 2 < n) (hn' : n ≤ 128)
    (hm : IsLeast {t | IsAdmissible n t} m) : m.Prime := by
  have ok : ∀ a ∈ anchors, IsAdmissible a.2 a.1 :=
    fun a ha => sep_sound (List.all_eq_true.mp anchors_ok a ha)
  have last := ok (1777,128) (by decide +kernel)
  have bound : m ≤ 1777 := hm.2 (admissible_mono hn' last)
  have hg := good_at m (by omega)
  simp only [good,quickPrime,Bool.or_eq_true,decide_eq_true_eq] at hg
  rcases hg with (small | prime) | ⟨ha,hp,hi,hij,hb,hit⟩
  · have cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by omega : ¬ 0 < 0) hm.1.1)
    · exact False.elim (hm.1.2 1 2 (by decide) (by decide) (by omega) (by decide +kernel))
    · decide
    · decide
    · exact False.elim (hm.1.2 2 3 (by decide) (by decide) (by omega) (by decide +kernel))
  · exact prime
  · exact False.elim (exclude_modulus hp hi hij hit (admissible_mono hb (ok _ ha)) n hm)
end Sun349537.Prefix
#print axioms Sun349537.Prefix.bounded
'''
Path(__file__).with_name('Bounded.lean').write_text(src)
