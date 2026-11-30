import PairMargin
import HistBoxSum

namespace HardinPairMargin
open HardinLattice HardinSingle Finset

def pairValue (f : ℕ → ℤ) (u v : HistFold.Term) : ℤ := u.2 * v.2 * f (u.1+v.1)
def valueAt (n : ℕ) (a b : Animal) (x y : ℕ) (f : ℕ → ℤ) :=
  pairValue f (relEntry n a (x,y)) (relEntry n b (x,y))

theorem pairOff {n w h x y : ℕ} {a b : Animal} (box : exactBox (a ∪ b) w h)
    (outside : n ≤ x+w ∨ n ≤ y+h) (f : ℕ → ℤ) : valueAt n a b x y f = 0 := by
  have bad : ¬∀ p ∈ a ∪ b, onBoard n (p+((x,y) : P)) := by
    intro allOn
    rcases outside with hx | hy
    · obtain ⟨z,hz,e⟩ := box.2.1
      have z' := (allOn z hz).2.1
      simp only [Prod.fst_add,e] at z'
      omega
    · obtain ⟨z,hz,e⟩ := box.2.2
      have z' := (allOn z hz).2.2.2
      simp only [Prod.snd_add,e] at z'
      omega
  unfold valueAt pairValue relEntry
  split_ifs with ha hb hb
  · exact (bad (fun p hp => (mem_union.mp hp).elim (ha.1 p) (hb.1 p))).elim
  all_goals simp

theorem pairSame {n m w h x y u v : ℕ} {a b : Animal} (box : bounded (a ∪ b) w h)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hx : x+w < n) (hy : y+h < n) (hu : u+w < m) (hv : v+h < m)
    (mx : margin n w x = margin m w u) (my : margin n h y = margin m h v) (f : ℕ → ℤ) :
    valueAt n a b x y f = valueAt m a b u v f := by
  unfold valueAt
  rw [relEntry_same (s:=a) (fun p hp => box p (mem_union_left _ hp)) hn hm hx hy hu hv mx my,
    relEntry_same (s:=b) (fun p hp => box p (mem_union_right _ hp)) hn hm hx hy hu hv mx my]

/-- Sum the two placements together over their common bounding box. Each axis
has two edge layers on either side and one interior class. -/
theorem jointQuadrature {n r w h : ℕ} {a b : Animal} (box : exactBox (a ∪ b) w h)
    (nx : w+5 ≤ n) (ny : h+5 ≤ n) (rx : w+5 ≤ r) (ry : h+5 ≤ r) (f : ℕ → ℤ) :
    (∑ x ∈ range n, ∑ y ∈ range n, valueAt n a b x y f) =
      ∑ i : Fin 5, (sampleCount n w i : ℤ) *
        ∑ j : Fin 5, (sampleCount n h j : ℤ) *
          valueAt r a b (samplePos r w i) (samplePos r h j) f := by
  have mid {d i : ℕ} (lo : 2 ≤ i) (hi : i+d+3 ≤ n) : margin n d i=margin n d 2 := by
    unfold margin; simp only [Prod.mk.injEq]; omega
  have stepX (i : ℕ) (lo : 2 ≤ i) (hi : i+w+3 ≤ n) :
      (∑ y ∈ range n, valueAt n a b i y f) = ∑ y ∈ range n, valueAt n a b 2 y f := by
    apply sum_congr rfl
    intro y _
    by_cases inside : y+h<n
    · exact pairSame box.1 (by omega) (by omega) (by omega) inside (by omega) inside (mid lo hi) rfl f
    · rw [pairOff box (Or.inr (by omega)) f,pairOff box (Or.inr (by omega)) f]
  rw [quadrature nx _ (fun x hx _ => sum_eq_zero (fun y _ => pairOff box (Or.inl (by omega)) f)) stepX]
  apply sum_congr rfl
  intro i _
  simp only [nsmul_eq_mul]
  congr 1
  have px := pos_fit nx i
  have stepY (j : ℕ) (lo : 2 ≤ j) (hi : j+h+3 ≤ n) :=
    pairSame box.1 (by omega : 2 ≤ n) (by omega : 2 ≤ n) px (by omega : j+h<n)
      px (by omega : 2+h<n) rfl (mid lo hi) f
  rw [quadrature ny _ (fun j hj _ => pairOff box (Or.inr (by omega)) f) stepY]
  apply sum_congr rfl
  intro j _
  simp only [nsmul_eq_mul]
  congr 1
  exact pairSame box.1 (by omega) (by omega) (pos_fit nx i) (pos_fit ny j) (pos_fit rx i)
    (pos_fit ry j) (pos_margin nx rx i) (pos_margin ny ry j) f

#print axioms jointQuadrature
end HardinPairMargin
