import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Cancel inverse pairs, extract disjoint polygon blocks, complete their boundary marks, and order them canonically. -/
open Set List Relation
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1

/-- Cyclic inverse pair cancellation either finds the sphere or leaves a reduced word. -/
def H1 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i).IsRotated (X.2.get j) → i = j) ∧
    (∀ a : Fin X.1, let c := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let orient {n : ℕ} (b : Bool) (u : List (Fin n × Bool)) :=
    if b then u.reverse.map (fun s => (s.1,!s.2)) else u
  let iso (X Y : F) := ∃ (ρ : Fin X.1 ≃ Fin Y.1) (flip : Fin X.1 → Bool)
      (σ : Fin X.2.length ≃ Fin Y.2.length) (rev : Fin X.2.length → Bool),
    ∀ i, ((X.2.get i).map (fun s => (ρ s.1,if flip s.1 then !s.2 else s.2))).IsRotated
      (orient (rev i) (Y.2.get (σ i)))
  let bisect (X Y : F) := ∃ e : Fin X.1,
    Y = ⟨X.1+1, X.2.map (flatMap (fun s =>
      if s.1 = e then
        (if s.2 then [(Fin.last X.1,true),(e.castSucc,true)] else [(e.castSucc,false),(Fin.last X.1,false)])
      else [(s.1.castSucc,s.2)]))⟩
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ (A≠[] ∨ B≠[]) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let step (X Y : F) := good X ∧ good Y ∧ (iso X Y ∨ bisect X Y ∨ cut X Y)
  let reduced (Y : F) := ∃ u, Y.2=[u] ∧ ∀ (a : Fin Y.1) (b : Bool) s, ¬u.IsRotated ((a,b)::(a,!b)::s)
  let bigon : F := ⟨1,[[(0,false)],[(0,true)]]⟩
  ∀ X : F, good X → X.2.length=1 → EqvGen step X bigon ∨ ∃ Y, good Y ∧ reduced Y ∧ EqvGen step X Y

/-- Extract disjoint handles, crosscaps and boundary marks from a reduced polygon. -/
def H2 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i).IsRotated (X.2.get j) → i = j) ∧
    (∀ a : Fin X.1, let c := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let orient {n : ℕ} (b : Bool) (u : List (Fin n × Bool)) :=
    if b then u.reverse.map (fun s => (s.1,!s.2)) else u
  let iso (X Y : F) := ∃ (ρ : Fin X.1 ≃ Fin Y.1) (flip : Fin X.1 → Bool)
      (σ : Fin X.2.length ≃ Fin Y.2.length) (rev : Fin X.2.length → Bool),
    ∀ i, ((X.2.get i).map (fun s => (ρ s.1,if flip s.1 then !s.2 else s.2))).IsRotated
      (orient (rev i) (Y.2.get (σ i)))
  let bisect (X Y : F) := ∃ e : Fin X.1,
    Y = ⟨X.1+1, X.2.map (flatMap (fun s =>
      if s.1 = e then
        (if s.2 then [(Fin.last X.1,true),(e.castSucc,true)] else [(e.castSucc,false),(Fin.last X.1,false)])
      else [(s.1.castSucc,s.2)]))⟩
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ (A≠[] ∨ B≠[]) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let step (X Y : F) := good X ∧ good Y ∧ (iso X Y ∨ bisect X Y ∨ cut X Y)
  let reduced (Y : F) := ∃ u, Y.2=[u] ∧ ∀ (a : Fin Y.1) (b : Bool) s, ¬u.IsRotated ((a,b)::(a,!b)::s)
  let blocks (c : Bool) (Y : F) := ∃ t : List (List (Fin Y.1 × Bool)), Y.2=[t.flatten] ∧
    (t.flatMap (fun v => (v.take ((v.length+1)/2)).map Prod.fst)).Nodup ∧
    ∀ v ∈ t, (c=false ∧ v.length=1) ∨ ∃ a b, v=[a,a] ∨ v=[a,b,(a.1,!a.2)] ∨ v=[(a.1,false),(b.1,false),(a.1,true),(b.1,true)]
  ∀ X : F, good X → reduced X → ∃ Y, good Y ∧ blocks false Y ∧ EqvGen step X Y

/-- Replace single boundary marks by completed three-letter boundary blocks. -/
def H3 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i).IsRotated (X.2.get j) → i = j) ∧
    (∀ a : Fin X.1, let c := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let orient {n : ℕ} (b : Bool) (u : List (Fin n × Bool)) :=
    if b then u.reverse.map (fun s => (s.1,!s.2)) else u
  let iso (X Y : F) := ∃ (ρ : Fin X.1 ≃ Fin Y.1) (flip : Fin X.1 → Bool)
      (σ : Fin X.2.length ≃ Fin Y.2.length) (rev : Fin X.2.length → Bool),
    ∀ i, ((X.2.get i).map (fun s => (ρ s.1,if flip s.1 then !s.2 else s.2))).IsRotated
      (orient (rev i) (Y.2.get (σ i)))
  let bisect (X Y : F) := ∃ e : Fin X.1,
    Y = ⟨X.1+1, X.2.map (flatMap (fun s =>
      if s.1 = e then
        (if s.2 then [(Fin.last X.1,true),(e.castSucc,true)] else [(e.castSucc,false),(Fin.last X.1,false)])
      else [(s.1.castSucc,s.2)]))⟩
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ (A≠[] ∨ B≠[]) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let step (X Y : F) := good X ∧ good Y ∧ (iso X Y ∨ bisect X Y ∨ cut X Y)
  let blocks (c : Bool) (Y : F) := ∃ t : List (List (Fin Y.1 × Bool)), Y.2=[t.flatten] ∧
    (t.flatMap (fun v => (v.take ((v.length+1)/2)).map Prod.fst)).Nodup ∧
    ∀ v ∈ t, (c=false ∧ v.length=1) ∨ ∃ a b, v=[a,a] ∨ v=[a,b,(a.1,!a.2)] ∨ v=[(a.1,false),(b.1,false),(a.1,true),(b.1,true)]
  ∀ X : F, good X → blocks false X → ∃ Y, good Y ∧ blocks true Y ∧ EqvGen step X Y

/-- Order completed blocks, convert mixed genus, and normalize the labels and signs. -/
def H4 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i) ~r (X.2.get j) → i = j) ∧
    (∀ a, let c : ℕ := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let orient {n : ℕ} (b : Bool) (u : List (Fin n × Bool)) :=
    if b then u.reverse.map (fun s => (s.1,!s.2)) else u
  let iso (X Y : F) := ∃ (ρ : Fin X.1 ≃ Fin Y.1) (flip : Fin X.1 → Bool)
      (σ : Fin X.2.length ≃ Fin Y.2.length) (rev : Fin X.2.length → Bool),
    ∀ i, ((X.2.get i).map (fun s => (ρ s.1,if flip s.1 then !s.2 else s.2))).IsRotated
      (orient (rev i) (Y.2.get (σ i)))
  let bisect (X Y : F) := ∃ e : Fin X.1, Y=⟨X.1+1,X.2.map (flatMap (fun s =>
    if s.1=e then orient s.2 [(e.castSucc,false),(Fin.last _,false)] else [(s.1.castSucc,s.2)]))⟩
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)) ~r (A++B) ∧ (A≠[] ∨ B≠[]) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let step X Y := good X ∧ good Y ∧ (iso X Y ∨ bisect X Y ∨ cut X Y)
  let completed (Y : F) := ∃ t, Y.2=[flatten t] ∧
    (t.flatMap (fun v => (v.take ((v.length+1)/2)).map Prod.fst)).Nodup ∧
    ∀ v ∈ t, ∃ a b, v=[a,a] ∨ v=[a,b,(a.1,!a.2)] ∨ v=[(a.1,false),(b.1,false),(a.1,true),(b.1,true)]
  let canon (X : F) (o : Bool) (p n : ℕ) := ∃ f : Fin X.1 ↪ ℕ,
    X.2.map (map (fun s => (f s.1,s.2))) = [
      (range p).flatMap (fun i => if o then let a := 2*i; [(a,false),(a+1,false),(a,true),(a+1,true)] else [(i,false),(i,false)]) ++
      (range n).flatMap (fun i => let c := (if o then 2*p else p)+2*i; [(c,false),(c+1,false),(c,true)])]
  ∀ X, good X → completed X → ∃ Y o p n, (1≤p ∨ o=true ∧ 1≤n) ∧ canon Y o p n ∧ EqvGen step X Y

theorem main : H1 → H2 → H3 → H4 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2.H1 := by
  intro cancel extract complete order X hX single
  rcases cancel X hX single with sphere | ⟨A,hA,reduced,cutA⟩
  · exact Or.inl sphere
  obtain ⟨B,hB,marked,cutB⟩ := extract A hA reduced
  obtain ⟨C,hC,⟨t,ht,distinct,done⟩,cutC⟩ := complete B hB marked
  obtain ⟨Y,o,p,n,param,canon,cutY⟩ := order C hC ⟨t,ht,distinct,fun v hv => (done v hv).resolve_left (fun h => Bool.noConfusion h.1)⟩
  exact Or.inr ⟨Y,o,p,n,param,canon,.trans _ _ _ cutA (.trans _ _ _ cutB (.trans _ _ _ cutC cutY))⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H1_R1
