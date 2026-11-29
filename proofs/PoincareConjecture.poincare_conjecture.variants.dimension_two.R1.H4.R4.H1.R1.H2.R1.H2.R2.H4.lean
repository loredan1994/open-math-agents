import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2
import Mathlib


/-! Compress the alphabet of a finite signed polygon, retaining every used edge and its sign. -/
namespace SurfaceWordAlphabet

theorem finite_alphabet (w : List (ℕ × Bool)) :
    ∃ (n : ℕ) (name : Fin n ↪ ℕ) (v : List (Fin n × Bool)),
      v.map (fun x => (name x.1,x.2)) = w ∧ ∀ j : Fin n, ∃ b : Bool, (j,b) ∈ v := by
  classical
  let label (i : Fin w.length) := (w.get i).1
  let S := Finset.univ.image label
  let code := Fintype.equivFin (↥S)
  let name : Fin (Fintype.card (↥S)) ↪ ℕ :=
    code.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i : Fin w.length) : label i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let token (i : Fin w.length) := (code ⟨label i,mem i⟩,(w.get i).2)
  refine ⟨_,name,List.ofFn token,?_,?_⟩
  · rw [List.map_ofFn]
    calc
      _ = List.ofFn (fun i : Fin w.length => w.get i) := by
        congr 1
        funext i
        change (↑(code.symm (code ⟨label i,mem i⟩)),(w.get i).2) = w.get i
        simp [label]
      _ = w := List.ofFn_get w
  · intro j
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show (code.symm j).val ∈ S from (code.symm j).property)
    refine ⟨(w.get i).2,List.mem_ofFn.mpr ⟨i,?_⟩⟩
    change (code ⟨label i,mem i⟩,(w.get i).2) = (j,(w.get i).2)
    have h : (⟨label i,mem i⟩ : ↥S) = code.symm j := Subtype.ext hi
    rw [h,code.apply_symm_apply]

def pairing {E : Type} (w : List (E × Bool))
    (z : ℝ → Metric.closedBall (0 : ℂ) 1) (u v : Metric.closedBall (0 : ℂ) 1) : Prop :=
  ∃ i j : Fin w.length, i ≠ j ∧ (w.get i).1 = (w.get j).1 ∧
    ∃ t : Set.Icc (0 : ℝ) 1, u = z ((i+t)/w.length) ∧
      v = z ((j+if (w.get i).2 = (w.get j).2 then (t:ℝ) else 1-t)/w.length)

/-- An injective relabeling leaves the gluing relation itself unchanged. -/
theorem pairing_rename {E F : Type} (name : E ↪ F) (w : List (E × Bool))
    (z : ℝ → Metric.closedBall (0 : ℂ) 1) (u v : Metric.closedBall (0 : ℂ) 1) :
    pairing (w.map (fun x => (name x.1,x.2))) z u v ↔ pairing w z u v := by
  let f (x : E × Bool) := (name x.1,x.2)
  let e := finCongr (List.length_map (f := f) (as := w))
  have hget (i : Fin (w.map f).length) : (w.map f).get i = f (w.get (e i)) := by
    simp [List.get_eq_getElem,e]
  constructor
  · rintro ⟨i,j,hij,he,t,hu,hv⟩
    change (w.map f)[i].1 = (w.map f)[j].1 at he
    refine ⟨e i,e j,fun eq => hij (e.injective eq),?_,t,?_,?_⟩
    · exact name.injective (by simpa [List.get_eq_getElem,e,f] using he)
    · simpa [e,f] using hu
    · simpa [List.get_eq_getElem,e,f] using hv
  · rintro ⟨i,j,hij,he,t,hu,hv⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    refine ⟨i,j,fun eq => hij (congrArg e eq),?_,t,?_,?_⟩
    · simpa [List.get_eq_getElem,e,f] using congrArg name he
    · simpa [e,f] using hu
    · simpa [List.get_eq_getElem,e,f] using hv

/-- Counting an edge in the finite alphabet agrees with the desk's multiplicity test
after restoring its original name. -/
theorem count_named {n : ℕ} (name : Fin n ↪ ℕ) (v : List (Fin n × Bool)) (j : Fin n) :
    (v.map Prod.fst).count j =
      ((v.map (fun x => (name x.1,x.2))).filter (fun a => a.1 == name j)).length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    by_cases h : a.1 = j
    · simp [List.count_cons, h, ih]
    · have hne : name a.1 ≠ name j := fun eq => h (name.injective eq)
      simp [List.count_cons, h, hne, ih]

end SurfaceWordAlphabet
open Set SurfaceWordAlphabet
namespace PoincareFiniteWord
abbrev Disk := Metric.closedBall (0:ℂ) 1
noncomputable def point (t : ℝ) : Disk := ⟨Real.fourierChar t,(Real.fourierChar t).2.le⟩
def Family := Σ n : ℕ, List (List (Fin n × Bool))
abbrev surface (X : Family) := Quot (fun u v : Fin X.2.length × Disk =>
    ∃ (i : Fin (X.2.get u.1).length) (j : Fin (X.2.get v.1).length),
      (u.1 ≠ v.1 ∨ i.val ≠ j.val) ∧ ((X.2.get u.1).get i).1 = ((X.2.get v.1).get j).1 ∧
      ∃ t : Icc (0:ℝ) 1, u.2 = point ((i+t)/(X.2.get u.1).length) ∧
        v.2 = point ((j + if ((X.2.get u.1).get i).2 = ((X.2.get v.1).get j).2 then (t:ℝ) else 1-t)/(X.2.get v.1).length))

noncomputable def single {n : ℕ} (w : List (Fin n × Bool)) : surface ⟨n,[w]⟩ ≃ₜ Quot (pairing w point) := by
  letI : Subsingleton (Fin [w].length) := inferInstanceAs (Subsingleton (Fin 1))
  let D := Metric.closedBall (0:ℂ) 1
  let h : Fin [w].length × D ≃ₜ D := {
    toFun := Prod.snd
    invFun := fun x => (0,x)
    left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_snd
    continuous_invFun := continuous_const.prodMk continuous_id }
  refine Homeomorph.Quot.congr h ?_
  rintro ⟨i,x⟩ ⟨j,y⟩
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i j
  constructor
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,fun eq => hd.elim (fun f => f rfl) (fun f => f (congrArg Fin.val eq)),hn,t,hx,hy⟩
  · rintro ⟨i,j,hd,hn,t,hx,hy⟩
    exact ⟨i,j,Or.inr (fun eq => hd (Fin.ext eq)),hn,t,hx,hy⟩


end PoincareFiniteWord
open PoincareFiniteWord

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H2_R2.H4 := by
  intro w hw cap
  obtain ⟨n,name,v,rfl,surj⟩ := finite_alphabet w
  have vn : v ≠ [] := fun h => hw (by simp [h])
  refine ⟨⟨n,[v]⟩,⟨by simp,?_,?_,?_⟩,rfl,?_⟩
  · simpa using Ne.symm vn
  · intro i j _
    exact @Subsingleton.elim (Fin 1) inferInstance i j
  · intro a
    obtain ⟨b,hb⟩ := surj a
    have pos := List.count_pos_iff.mpr (List.mem_map.mpr ⟨(a,b),hb,rfl⟩ : a ∈ v.map Prod.fst)
    have bd := cap (name a)
    rw [←count_named] at bd
    change ([v].flatten.map Prod.fst).count a = 1 ∨ ([v].flatten.map Prod.fst).count a = 2
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    omega
  · let e := Homeomorph.Quot.congrRight (fun x y => pairing_rename name v point x y)
    exact ⟨e.trans (single v).symm⟩
