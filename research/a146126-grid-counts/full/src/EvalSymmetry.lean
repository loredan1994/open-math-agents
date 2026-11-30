import Mathlib

namespace GridSymmetry
open Finset
open scoped Classical

abbrev Vec := Fin 9 → Nat
abbrev Hist := List (Vec × Int)
def rot (p : Equiv.Perm (Fin 9)) (v : Vec) : Vec := fun i => v (p i)
def rotTerm (p : Equiv.Perm (Fin 9)) (e : Vec × Int) : Vec × Int := (rot p e.1,e.2)
def valid (v : Vec) : Prop := ∀ i, v i ≤ 5

noncomputable def term (V : Vec → Int) (s : Vec) (i : Fin 9) (e : Vec × Int) : Int :=
  if e.1 ≤ s then (e.1 i : Int) * e.2 * V (s-e.1) else 0

def obeys (H : Hist) (V : Vec → Int) : Prop :=
  V 0 = 1 ∧ ∀ s, valid s → ∀ i, s i ≠ 0 →
    (2*(s i : Int))*V s = (H.map (term V s i)).sum

theorem unique (H : Hist) {V W : Vec → Int} (hV : obeys H V) (hW : obeys H W)
    (s : Vec) (hs : valid s) : V s = W s := by
  classical
  let mass (x : Vec) : Nat := ∑ i, x i
  generalize hmass : mass s = m
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases z : s = 0
    · simpa [z,hV.1,hW.1]
    · obtain ⟨i,hi⟩ : ∃ i, s i ≠ 0 := by by_contra! h; exact z (funext h)
      have same (e : Vec × Int) : term V s i e = term W s i e := by
        by_cases cap : e.1 ≤ s
        · by_cases empty : e.1 i = 0
          · simp [term,cap,empty]
          · have smaller : mass (s-e.1) < mass s := by
              apply sum_lt_sum (fun j _ => Nat.sub_le (s j) (e.1 j))
              exact ⟨i,mem_univ _, by have := cap i; change s i - e.1 i < s i; omega⟩
            have good : valid (s-e.1) := fun j => (Nat.sub_le ..).trans (hs j)
            have recEq := ih _ (hmass ▸ smaller) _ good rfl
            simp [term,cap,recEq]
        · simp [term,cap]
      have lists : H.map (term V s i) = H.map (term W s i) :=
        List.map_congr_left (fun e _ => same e)
      have eq := (hV.2 s hs i hi).trans ((congrArg List.sum lists).trans (hW.2 s hs i hi).symm)
      exact mul_left_cancel₀ (by exact mul_ne_zero (by decide) (by exact_mod_cast hi)) eq

theorem obeys_rot (p : Equiv.Perm (Fin 9)) (H : Hist)
    (perm : (H.map (rotTerm p)).Perm H) {V : Vec → Int} (h : obeys H V) :
    obeys H (fun s => V (rot p s)) := by
  constructor
  · exact h.1
  · intro s hs i hi
    have valid' : valid (rot p s) := fun j => hs (p j)
    have digit : rot p s (p.symm i) = s i := by simp [rot]
    have lhs := h.2 (rot p s) valid' (p.symm i) (digit ▸ hi)
    rw [digit] at lhs
    refine lhs.trans ?_
    have P := (perm.symm.map (term V (rot p s) (p.symm i))).sum_eq
    apply P.trans
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    have bound : rot p e.1 ≤ rot p s ↔ e.1 ≤ s :=
      ⟨fun h j => by simpa [rot] using h (p.symm j),fun h j => h (p j)⟩
    simp [Function.comp_apply,term,rotTerm,bound,rot]
    rfl

theorem invariant (p : Equiv.Perm (Fin 9)) (H : Hist)
    (perm : (H.map (rotTerm p)).Perm H) {V : Vec → Int} (h : obeys H V)
    (s : Vec) (hs : valid s) : V (rot p s) = V s :=
  unique H (obeys_rot p H perm h) h s hs

#print axioms invariant
end GridSymmetry
