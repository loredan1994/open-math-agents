import PairTranslation
import PairSampleSum

namespace HardinPairMargin
open Finset HardinGrow HardinLattice HardinSingle

def board (n : ℕ) : Finset P := (univ : Finset (Cell n)).image pos

@[simp] theorem mem_board {n : ℕ} (x : P) : x ∈ board n ↔ onBoard n x := by
  simp only [board,mem_image,mem_univ,true_and,onBoard_iff]

def lowCorner (d : P) : P := (min 0 d.1,min 0 d.2)

theorem jointOn {n : ℕ} {p q : P} (hp : onBoard n p) (hq : onBoard n q) :
    onBoard n (p+lowCorner (q-p)) := by
  simp only [onBoard,lowCorner,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at *
  omega

def boardPairs (n : ℕ) (d : P) := ((board n) ×ˢ (board n)).filter fun z => z.2-z.1=d

def jointAnchors (n : ℕ) (d : P) := (board n).filter fun x =>
  onBoard n (x-lowCorner d) ∧ onBoard n (x+d-lowCorner d)

/-- Change from an ordered pair of anchors at fixed displacement to the
coordinatewise minimum of those anchors. -/
theorem rebaseSum {M : Type*} [AddCommMonoid M] (n : ℕ) (d : P) (f : P → P → M) :
    ∑ z ∈ boardPairs n d, f z.1 z.2 =
    ∑ x ∈ jointAnchors n d, f (x-lowCorner d) (x+d-lowCorner d) := by
  apply sum_bij (fun z _ => z.1+lowCorner d)
  · rintro ⟨p,q⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    change q-p=d at e
    subst d
    apply mem_filter.mpr
    refine ⟨(mem_board _).mpr (jointOn ((mem_board _).mp hp) ((mem_board _).mp hq)),?_⟩
    convert And.intro ((mem_board _).mp hp) ((mem_board _).mp hq) using 2 <;> congr 1 <;> abel
  · rintro ⟨p,q⟩ h ⟨u,v⟩ k eq
    have h1 : q-p=d := (mem_filter.mp h).2
    have h2 : v-u=d := (mem_filter.mp k).2
    have pu : p=u := add_right_cancel eq
    subst u
    exact Prod.ext rfl (sub_left_inj.mp (h1.trans h2.symm))
  · intro x hx
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hx
    refine ⟨(x-lowCorner d,x+d-lowCorner d),mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_board _).mpr ha,(mem_board _).mpr hb⟩,?_⟩,?_⟩ <;> dsimp <;> abel
  · rintro ⟨p,q⟩ hpq
    have h : q-p=d := (mem_filter.mp hpq).2
    subst d
    dsimp
    congr 1 <;> abel

#print axioms rebaseSum
end HardinPairMargin
