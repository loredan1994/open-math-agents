import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1
import Mathlib

/-! Normalize signed face words by edge subdivisions, face cuts and changes of orientation.
The combinatorial moves are those of Gallier–Xu and the ClassificationOfSurfaces contributors. -/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2

/-- Normalize a one-face list to one of the canonical signed polygon schemes. -/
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
    Y = ⟨X.1+1, X.2.map (List.flatMap (fun s =>
      if s.1 = e then
        (if s.2 then [(Fin.last X.1,true),(e.castSucc,true)] else [(e.castSucc,false),(Fin.last X.1,false)])
      else [(s.1.castSucc,s.2)]))⟩
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ (A≠[] ∨ B≠[]) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, List.ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let step (X Y : F) := good X ∧ good Y ∧ (iso X Y ∨ bisect X Y ∨ cut X Y)
  let bigon : F := ⟨1,[[(0,false)],[(0,true)]]⟩
  let canon (X : F) (o : Bool) (p n : ℕ) := ∃ f : Fin X.1 ↪ ℕ,
    X.2.map (List.map (fun s => (f s.1,s.2))) = [
      (List.range p).flatMap (fun i => if o then [(2*i,false),(2*i+1,false),(2*i,true),(2*i+1,true)] else [(i,false),(i,false)]) ++
      (List.range n).flatMap (fun i => let c := (if o then 2*p else p)+2*i; [(c,false),(c+1,false),(c,true)])]
  ∀ X : F, good X → X.2.length=1 → Relation.EqvGen step X bigon ∨
    ∃ (Y : F) (o : Bool) (p n : ℕ), (1 ≤ p ∨ o=true ∧ 1 ≤ n) ∧ canon Y o p n ∧ Relation.EqvGen step X Y

/-- Each individual subdivision, cut, or change of oriented coordinates preserves the quotient. -/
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
    Y = ⟨X.1+1, X.2.map (List.flatMap (fun s =>
      if s.1 = e then
        (if s.2 then [(Fin.last X.1,true),(e.castSucc,true)] else [(e.castSucc,false),(Fin.last X.1,false)])
      else [(s.1.castSucc,s.2)]))⟩
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ (A≠[] ∨ B≠[]) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, List.ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let step (X Y : F) := good X ∧ good Y ∧ (iso X Y ∨ bisect X Y ∨ cut X Y)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  ∀ X Y : F, step X Y → Nonempty (S X ≃ₜ S Y)

/-- Identify the geometric quotient of a canonical list of words. -/
def H3 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let bigon : F := ⟨1,[[(0,false)],[(0,true)]]⟩
  let canon (X : F) (o : Bool) (p n : ℕ) := ∃ f : Fin X.1 ↪ ℕ,
    X.2.map (List.map (fun s => (f s.1,s.2))) = [
      (List.range p).flatMap (fun i => if o then [(2*i,false),(2*i+1,false),(2*i,true),(2*i+1,true)] else [(i,false),(i,false)]) ++
      (List.range n).flatMap (fun i => let c := (if o then 2*p else p)+2*i; [(c,false),(c+1,false),(c,true)])]
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  Nonempty (S bigon ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ∀ (X : F) (o : Bool) (p n : ℕ), (1 ≤ p ∨ o=true ∧ 1 ≤ n) → canon X o p n → Nonempty (S X ≃ₜ Quot (R o p n))

/-- Compress the finite set of names in a nonempty signed word and use it as the only face. -/
def H4 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i).IsRotated (X.2.get j) → i = j) ∧
    (∀ a : Fin X.1, let c := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  let Q (w : List (ℕ × Bool)) := Quot (fun a b : D =>
    ∃ (i j : Fin w.length), i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Icc (0 : ℝ) 1, a = z ((i+t)/w.length) ∧
      b = z ((j + if (w.get i).2 = (w.get j).2 then (t : ℝ) else 1-t)/w.length))
  ∀ w : List (ℕ × Bool), w ≠ [] → (∀ e, (w.filter (fun s => s.1 == e)).length ≤ 2) →
    ∃ X : F, good X ∧ X.2.length=1 ∧ Nonempty (Q w ≃ₜ S X)

theorem main : H1 → H2 → H3 → H4 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1.H2 := by
  intro normal move model initial w hw cap
  obtain ⟨X,hX,hf,⟨ein⟩⟩ := initial w hw cap
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  have along {X Y : F} {step : F → F → Prop} (primitive : ∀ x y, step x y → Nonempty (S x ≃ₜ S y))
      (chain : Relation.EqvGen step X Y) : Nonempty (S X ≃ₜ S Y) := by
    induction chain with
    | rel x y h => exact primitive x y h
    | refl x => exact ⟨Homeomorph.refl _⟩
    | symm x y _ ih => exact ih.map Homeomorph.symm
    | trans x y z _ _ ih1 ih2 => exact ⟨ih1.some.trans ih2.some⟩
  rcases normal X hX hf with hs | ⟨Y,o,p,n,hp,hc,hchain⟩
  · exact Or.inl ⟨(ein.trans (along move hs).some).trans model.1.some⟩
  · exact Or.inr ⟨o,p,n,hp,⟨(ein.trans (along move hchain).some).trans (model.2 Y o p n hp hc).some⟩⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2
