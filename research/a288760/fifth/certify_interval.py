from integers import load5
from pathlib import Path

inputs = sorted(a for a, b in load5() if b == 1)
available = set(inputs)
witness = [next(a for a in inputs if k-a in available or k+a in available) for k in range(9719)]
assert max(witness) < 1024
pages = [sum(a << (10*j) for j, a in enumerate(witness[i:i+128])) for i in range(0, len(witness), 128)]
def tree(lo, hi):
    if hi-lo == 1:
        return hex(pages[lo])
    mid = (lo+hi)//2
    return f'(if i < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
src = '''import SixthInputs
namespace Reachable.Natural.Small
open OMA.S_oeis_a288760
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
'''
src += 'private def page (i : ℕ) : ℕ := '+tree(0,len(pages))+'\n'
src += '''
private def shiftFor (k : ℕ) := (page (k / 128) >>> (10 * (k % 128))) % 1024
private def valid (k : ℕ) : Bool :=
  let a := shiftFor k
  let mask := cover5.lookup 1
  mask.testBit a && Reachable.Translation.hit mask (a*1) k

private theorem allValid : (List.range 9719).all valid = true := by decide +kernel

theorem initial_interval {k : ℕ} (h : k < 9719) : (k : ℚ) ∈ S 6 := by
  have hw := List.all_eq_true.mp allValid k (List.mem_range.mpr h)
  simp only [valid, Bool.and_eq_true] at hw
  obtain ⟨ha,hk⟩ := hw
  simpa using translated_reachable (d := 1) (a := shiftFor k) (k := k) (by decide) ha hk

theorem integer_slice_through_9718 :
    ((Finset.range 9719).filter (fun (k : ℕ) => (k : ℚ) ∈ S 6)).card = 9719 := by
  have he : (Finset.range 9719).filter (fun (k : ℕ) => (k : ℚ) ∈ S 6) = Finset.range 9719 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.left,fun h => ⟨h,initial_interval h⟩⟩
  rw [he, Finset.card_range]
end Reachable.Natural.Small
#print axioms Reachable.Natural.Small.integer_slice_through_9718
'''
Path('InitialIntegers.lean').write_text(src)
