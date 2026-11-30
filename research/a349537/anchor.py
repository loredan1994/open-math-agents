from pathlib import Path
from nearby import val

def tree(values,lo,hi):
    if hi-lo==1:return hex(values[lo])
    mid=(lo+hi)//2
    return f'(if t < {mid} then {tree(values,lo,mid)} else {tree(values,mid,hi)})'

def chunks(name,check,n,width):
    chunks=(n+width-1)//width
    s=''
    for i in range(chunks):
        start=i*width
        s+=f'private theorem {name}{i} : (List.range {min(width,n-start)}).all (fun j => {check} ({start}+j)) = true := by decide +kernel\n'
    def prove(lo,hi,indent):
        pad=' '*indent
        if hi-lo==1:
            a=lo*width
            return pad+f'have h := List.all_eq_true.mp {name}{lo} (i-{a}) (List.mem_range.mpr (by omega))\n'+pad+f'rwa [show {a}+(i-{a})=i by omega] at h\n'
        mid=(lo+hi)//2
        return pad+f'by_cases h{mid} : i < {mid*width}\n'+pad+'·\n'+prove(lo,mid,indent+2)+pad+'·\n'+prove(mid,hi,indent+2)
    return s+f'theorem {name}_all (i : ℕ) (hi : i < {n}) : {check} i = true := by\n'+prove(0,chunks,2)
def emit():
    n=26285;m=29072833;inds=sorted(range(n),key=lambda i:val(i+1)%m)
    pages=[sum(v << (15*j) for j,v in enumerate(inds[i:i+128])) for i in range(0,n,128)]
    src='''import OMAStatements.S_oeis_a349537
namespace Sun349537.Anchor
open OMA.S_oeis_a349537
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
'''
    src+='private def page (t : ℕ) : ℕ := '+tree(pages,0,len(pages))+'\n'
    src+='''
def index (i : ℕ) := ((page (i/128) >>> (15*(i%128))) % 32768) % 26285
def res (i : ℕ) := (33*(i+1)^2*((i+1)^3+1)) % 29072833
def increasing (i : ℕ) := decide (res (index i) < res (index (i+1)))
'''
    src+=chunks('inc','increasing',n-1,512)
    src+='''
theorem separates : IsAdmissible 26285 29072833 := by
  let f : Fin 26285 → Fin 26285 := fun i => ⟨index i.val,Nat.mod_lt _ (by decide)⟩
  let g : Fin 26285 → ℕ := fun i => res i.val
  have mono : StrictMono (g ∘ f) := Fin.strictMono_iff_lt_succ.mpr fun i =>
    of_decide_eq_true (inc_all i.val i.isLt)
  have injf : Function.Injective f := fun _ _ h => mono.injective (congrArg g h)
  have surj := Finite.surjective_of_injective injf
  have injg : Function.Injective g := by
    intro x y he
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    exact congrArg f (mono.injective he)
  refine ⟨by decide,?_⟩
  intro i j hi hij hj he
  have eq : g ⟨i-1,by omega⟩ = g ⟨j-1,by omega⟩ := by
    simpa [g,res,Nat.ModEq,Nat.sub_add_cancel hi,Nat.sub_add_cancel (show 1 ≤ j by omega)] using he
  have hh := congrArg Fin.val (injg eq)
  change i-1 = j-1 at hh
  omega
end Sun349537.Anchor
#print axioms Sun349537.Anchor.separates
'''
    Path(__file__).with_name('Anchor.lean').write_text(src)
if __name__=='__main__':emit()
