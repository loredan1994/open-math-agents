import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Realizing the three elementary changes of a signed polygon scheme. -/
open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H2_R1

/-- Changing signed edge names, face coordinates and cyclic starting points preserves the quotient. -/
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
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  ∀ X Y : F, good X → good Y → iso X Y → Nonempty (S X ≃ₜ S Y)

/-- Inserting a vertex on a repeatedly or singly used edge preserves the quotient. -/
def H2 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i).IsRotated (X.2.get j) → i = j) ∧
    (∀ a : Fin X.1, let c := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let bisect (X Y : F) := ∃ e : Fin X.1,
    Y = ⟨X.1+1, X.2.map (List.flatMap (fun s =>
      if s.1 = e then
        (if s.2 then [(Fin.last X.1,true),(e.castSucc,true)] else [(e.castSucc,false),(Fin.last X.1,false)])
      else [(s.1.castSucc,s.2)]))⟩
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  ∀ X Y : F, good X → good Y → bisect X Y → Nonempty (S X ≃ₜ S Y)

/-- A diagonal across two distinct boundary positions splits a polygon into two disks. -/
def H3 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i).IsRotated (X.2.get j) → i = j) ∧
    (∀ a : Fin X.1, let c := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let orient {n : ℕ} (b : Bool) (u : List (Fin n × Bool)) :=
    if b then u.reverse.map (fun s => (s.1,!s.2)) else u
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ (A≠[] ∧ B≠[]) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, List.ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  ∀ X Y : F, good X → good Y → cut X Y → Nonempty (S X ≃ₜ S Y)

/-- A diagonal starting and ending at a single boundary position splits off a monogon. -/
def H4 : Prop :=
  let F := Σ n : ℕ, List (List (Fin n × Bool))
  let good (X : F) := X.2 ≠ [] ∧ [] ∉ X.2 ∧
    (∀ i j : Fin X.2.length, (X.2.get i).IsRotated (X.2.get j) → i = j) ∧
    (∀ a : Fin X.1, let c := (X.2.flatten.map Prod.fst).count a; c = 1 ∨ c = 2)
  let orient {n : ℕ} (b : Bool) (u : List (Fin n × Bool)) :=
    if b then u.reverse.map (fun s => (s.1,!s.2)) else u
  let cut (X Y : F) := ∃ (i : Fin X.2.length) (rev : Bool) (A B : List (Fin X.1 × Bool)),
    (orient rev (X.2.get i)).IsRotated (A++B) ∧ ((A=[] ∧ B≠[]) ∨ (A≠[] ∧ B=[])) ∧
    let retain (w : List (Fin X.1 × Bool)) := w.map (fun x => (x.1.castSucc,x.2))
    let left := orient rev (retain A ++ [(Fin.last X.1,false)])
    let right := orient rev ((Fin.last X.1,true)::retain B)
    Y = ⟨X.1+1, List.ofFn (Fin.lastCases right (fun j => if j=i then left else retain (X.2.get j)))⟩
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let S (X : F) := Quot (fun u v : Fin X.2.length × D =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = z ((i+t)/(X.2.get u.1).length) ∧
        v.2 = z ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))
  ∀ X Y : F, good X → good Y → cut X Y → Nonempty (S X ≃ₜ S Y)

theorem main : H1 → H2 → H3 → H4 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2.H2 := by
  intro rename midpoint split monogon X Y step
  rcases step with ⟨hX,hY,h | h | ⟨i,r,A,B,rot,nonempty,insp⟩⟩
  · exact rename X Y hX hY h
  · exact midpoint X Y hX hY h
  · by_cases ha : A=[]
    · exact monogon X Y hX hY ⟨i,r,A,B,rot,Or.inl ⟨ha,nonempty.elim (fun h => (h ha).elim) id⟩,insp⟩
    · by_cases hb : B=[]
      · exact monogon X Y hX hY ⟨i,r,A,B,rot,Or.inr ⟨ha,hb⟩,insp⟩
      · exact split X Y hX hY ⟨i,r,A,B,rot,⟨ha,hb⟩,insp⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2_H2_R1
