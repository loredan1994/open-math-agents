import Unconditional

namespace SquareAverages.Certificate

structure Window where
  start : ℕ
  len : ℕ
deriving DecidableEq

def Window.fits (u : Window) (w : List ℕ) : Bool :=
  decide (0 < u.len ∧ u.len ≤ 11 ∧ u.start+u.len ≤ w.length ∧ u.len ∣ 27720)

def weight (u : Window) (w : List ℕ) : ℕ :=
  (∑ i ∈ Finset.range u.len, w[u.start+i]?.getD 0) * (27720 / u.len)

def agrees (b : ℕ → ℤ) (A D : ℤ) (w : List ℕ) :=
  ∀ i, i < w.length → b i = A + (w[i]?.getD 0 : ℕ)*D

theorem extract {b : ℕ → ℤ} {A D : ℤ} {w : List ℕ} (g : Good 11 b)
    (h : agrees b A D w) (u : Window) (ok : u.fits w = true) :
    ∃ m : ℤ, 27720*m^2 = 27720*A + (weight u w : ℤ)*D := by
  obtain ⟨pos,le,ends,div⟩ := of_decide_eq_true ok
  obtain ⟨m,hm⟩ := g u.start u.len pos le
  have sub (i : ℕ) (hi : i ∈ Finset.range u.len) := h (u.start+i) (by have := Finset.mem_range.mp hi; omega)
  rw [Finset.sum_congr rfl sub, Finset.sum_add_distrib, ← Finset.sum_mul] at hm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hm
  have cancel : ((27720/u.len : ℕ):ℤ)*(u.len:ℤ)=27720 := by exact_mod_cast Nat.div_mul_cancel div
  refine ⟨m, ?_⟩
  unfold weight
  simp only [Nat.cast_mul,Nat.cast_sum]
  linear_combination -((27720/u.len : ℕ):ℤ)*hm + (A-m^2)*cancel

def aligned (w : List ℕ) (a b c d : Window) : Bool :=
  a.fits w && b.fits w && c.fits w && d.fits w &&
    decide (weight a w + weight c w = 2*weight b w ∧
    weight b w + weight d w = 2*weight c w ∧ weight a w < weight b w)

theorem zero_of_aligned {f : ℕ → ℤ} {A D : ℤ} {w : List ℕ}
    (g : Good 11 f) (h : agrees f A D w) (a b c d : Window)
    (ok : aligned w a b c d = true) : D = 0 := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,p,q,lt⟩ := ok
  obtain ⟨r,er⟩ := extract g h a ha
  obtain ⟨s,es⟩ := extract g h b hb
  obtain ⟨t,et⟩ := extract g h c hc
  obtain ⟨v,ev⟩ := extract g h d hd
  have p' : (weight a w:ℤ) + weight c w = 2*(weight b w:ℤ) := by exact_mod_cast p
  have q' : (weight b w:ℤ) + weight d w = 2*(weight c w:ℤ) := by exact_mod_cast q
  have hp : 27720*(r^2+t^2) = 27720*(2*s^2) := by linear_combination er+et-2*es+D*p'
  have hq : 27720*(s^2+v^2) = 27720*(2*t^2) := by linear_combination es+ev-2*et+D*q'
  have eq := fermatFour_proved r s t v (by omega) (by omega)
  have diff : ((weight b w:ℤ) - weight a w)*D = 0 := by linear_combination er-es-27720*eq
  exact (mul_eq_zero.mp diff).resolve_left (by exact sub_ne_zero.mpr (by exact_mod_cast lt.ne'))

inductive Tree where
  | branch (a b c : Tree)
  | witness (a b c d : Window)
  | constant

def ok : Tree → List ℕ → Bool
  | .branch a b c, w => decide (w.length < 11) && (ok a (w++[0]) && ok b (w++[1]) && ok c (w++[2]))
  | .witness a b c d, w => aligned w a b c d
  | .constant, w => decide (w.length = 11 ∧ ∀ i : Fin 11, w[i.val]?.getD 0 = w[0]?.getD 0)

theorem snoc {f : ℕ → ℤ} {A D : ℤ} {w : List ℕ} (h : agrees f A D w)
    (t : ℕ) (v : f w.length = A + (t:ℤ)*D) : agrees f A D (w++[t]) := by
  intro i hi
  by_cases small : i < w.length
  · simpa [List.getElem?_append,small] using h i small
  · have eq : i = w.length := by simp at hi; omega
    subst i
    simpa [List.getElem?_append] using v

theorem sound (t : Tree) {f : ℕ → ℤ} {A D : ℤ} (g : Good 11 f)
    (vals : ∀ i < 11, ∃ d : Fin 3, f i = A + (d.val:ℤ)*D) :
    ∀ w, ok t w = true → agrees f A D w → ∀ j < 11, f j = f 0 := by
  induction t with
  | branch ta tb tc ia ib ic =>
    intro w hw hm
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨small,⟨ha,hb⟩,hc⟩ := hw
    obtain ⟨d,v⟩ := vals w.length small
    fin_cases d
    · exact ia (w++[0]) ha (snoc hm 0 v)
    · exact ib (w++[1]) hb (snoc hm 1 v)
    · exact ic (w++[2]) hc (snoc hm 2 v)
  | witness a b c d =>
    intro w hw hm j hj
    have zero := zero_of_aligned g hm a b c d hw
    obtain ⟨_,v⟩ := vals j hj
    obtain ⟨_,u⟩ := vals 0 (by decide)
    simp_all
  | constant =>
    intro w hw hm j hj
    obtain ⟨len,eq⟩ := of_decide_eq_true hw
    rw [hm j (by omega), hm 0 (by omega), eq ⟨j,hj⟩]

end SquareAverages.Certificate
