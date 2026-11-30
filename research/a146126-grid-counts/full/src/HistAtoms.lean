import HistLedger
import HistAudit
namespace HardinSingle
open Finset HistAudit

def buildAtom (wx wy key i j : ℕ) : Atom :=
  let a := if i=2 then 9-wx else 1
  let b := if j=2 then 9-wy else 1
  let x := if i=2 then 1 else 0
  let y := if j=2 then 1 else 0
  ⟨key,a*b,a*y+b*x,x*y⟩

theorem build_value {n wx wy k : ℕ} (i j : Fin 5) (hn : 13 ≤ n) (x : wx+5 ≤ 13) (y : wy+5 ≤ 13)
    (f : ℕ → ℤ) : (buildAtom wx wy k i.val j.val).value n f =
        termAt f (termOf k (sampleCount n wx i*sampleCount n wy j)) := by
  have ax : 13-wx-4=9-wx := by omega
  have ay : 13-wy-4=9-wy := by omega
  by_cases h : k=0
  · simp [h,buildAtom,Atom.value,termAt,termOf]
  rw [count_linear hn x,count_linear hn y]
  simp only [termAt,termOf,h,if_false,Atom.value,buildAtom,sampleCount,midFlag,ax,ay]
  push_cast
  ring

def point (r : SignatureRow) (q : ℕ) : Atom :=
  buildAtom r.wx r.wy (r.keys[q]?.getD 0) (q/5) (q%5)

def event (index : ℕ) : Atom :=
  match rows[index/25]? with
  | some r => point r (index%25)
  | none => default

theorem indices_eq : indices = List.ofFn (fun q : Fin 25 => finProdFinEquiv.symm q : Fin 25 → Fin 5 × Fin 5) := by decide +kernel

theorem at_signature (r : SignatureRow) (i j : Fin 5) :
    r.keys[(5*i.val+j.val)]?.getD 0 = tag (probe 13 r.wx r.wy r.shape (i,j)) := by
  rw [← r.certified,signature_indices,indices_eq,List.map_ofFn]
  let k : Fin 25 := finProdFinEquiv (i,j)
  have eq : 5*i.val+j.val=k.val := by simp [k,finProdFinEquiv,Nat.add_comm]
  rw [eq,List.getElem?_ofFn,dif_pos k.isLt]
  change tag (probe 13 r.wx r.wy r.shape (finProdFinEquiv.symm k)) = _
  simp [k]

theorem row_points (r : SignatureRow) {n : ℕ} (hn : 13 ≤ n) (f : ℕ → ℤ) :
    (∑ q : Fin 25, (point r q.val).value n f) = HistFold.eval f (fromTags n r.wx r.wy r.keys) := by
  rw [←r.certified,fromTags_correct,sampleHist_stats]
  rw [← (finProdFinEquiv (m:=5) (n:=5)).sum_comp (fun q => (point r q.val).value n f), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have e : (finProdFinEquiv (i,j)).val=5*i.val+j.val := by simp [finProdFinEquiv,Nat.add_comm]
  have div : (5*i.val+j.val)/5=i.val := by omega
  have mod : (5*i.val+j.val)%5=j.val := by omega
  rw [point,e,div,mod,at_signature,build_value i j hn r.limited.1 r.limited.2 f,tag_probe]
  simp [termAt,probe,mul_assoc]

theorem sum_by_get {α : Type*} (xs : List α) (g : α → ℤ) :
    (xs.map g).sum = ∑ i : Fin xs.length, g (xs[i]) := by
  calc
    _ = ((List.ofFn xs.get).map g).sum := congrArg (fun l => (l.map g).sum) (List.ofFn_get xs).symm
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl

theorem event_sum (n : ℕ) (hn : 13 ≤ n) (f : ℕ → ℤ) :
    ((List.range 6850).map (fun i => (event i).value n f)).sum = HistFold.eval f (signedSingle n) := by
  let indices : Fin rows.length × Fin 25 ≃ Fin (rows.length*25) := finProdFinEquiv
  have nr : rows.length*25=6850 := by decide +kernel
  have rangeAs (m : ℕ) : List.range m=List.ofFn (fun q : Fin m => q.val) := by
    apply List.ext_getElem <;> simp
  rw [←nr,rangeAs,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [←indices.sum_comp (fun q => (event q.val).value n f),Fintype.sum_prod_type]
  rw [signedSingle,HistFold.eval_tally]
  simp only [HistFold.eval,List.flatMap_def,List.map_flatten,List.map_map,List.sum_flatten,Function.comp_def]
  rw [sum_by_get]
  apply sum_congr rfl
  intro i _
  change _ = HistFold.eval f (fromTags n rows[i].wx rows[i].wy rows[i].keys)
  rw [←row_points (rows[i]) hn f]
  apply sum_congr rfl
  intro j _
  have e : (indices (i,j)).val=25*i.val+j.val := by simp [indices,finProdFinEquiv,Nat.add_comm]
  have d : (25*i.val+j.val)/25=i.val := by omega
  have m : (25*i.val+j.val)%25=j.val := by omega
  simp only [event,e,d,m,List.getElem?_eq_getElem i.isLt]
  rfl

end HardinSingle
#print axioms HardinSingle.event_sum
