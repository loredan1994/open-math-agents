import HistAxis
import HistMargin
import HistQuotient

namespace HardinSingle
open Finset HardinLattice HardinGrow

def samplePos (n w : ℕ) (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => n-w-2 | _ => n-w-1

def sampleCount (n w : ℕ) (i : Fin 5) : ℕ :=
  if i.val=2 then n-w-4 else 1

theorem samples_index (n r w : ℕ) : samples n r w =
    List.ofFn (fun i : Fin 5 => (samplePos r w i,sampleCount n w i)) := by rfl

theorem pos_fit {n w : ℕ} (h : w+5 ≤ n) (i : Fin 5) : samplePos n w i + w < n := by
  fin_cases i <;> simp [samplePos] <;> omega

theorem pos_margin {n r w : ℕ} (hn : w+5 ≤ n) (hr : w+5 ≤ r) (i : Fin 5) :
    margin n w (samplePos n w i) = margin r w (samplePos r w i) := by
  fin_cases i <;> simp only [samplePos,margin,Prod.mk.injEq] <;> norm_num <;> omega

theorem quadrature {A : Type*} [AddCommMonoid A] {n w : ℕ} (hw : w+5 ≤ n)
    (g : ℕ → A) (outside : ∀ i, n-w ≤ i → i < n → g i=0)
    (mid : ∀ i, 2 ≤ i → i+w+3 ≤ n → g i=g 2) :
    (∑ i ∈ range n, g i) = ∑ i : Fin 5, sampleCount n w i • g (samplePos n w i) := by
  rw [HardinAxis.discard (m := n-w) (by omega) _ outside]
  have hz : n-w=n-w-1+1 := by omega
  rw [hz,HardinAxis.five (by omega) g (fun i h h' => mid _ h (by omega))]
  have z : n-w-1-3=n-w-4 := by omega
  have z' : n-w-1-1=n-w-2 := by omega
  simp [Fin.sum_univ_succ,sampleCount,samplePos,z,z',add_assoc]

/-- The bounding box records a shape's extrema. -/
def exactBox (s : Animal) (wx wy : ℕ) : Prop :=
  bounded s wx wy ∧ (∃ z∈s, z.1=wx) ∧ ∃ z∈s, z.2=wy

theorem offbox {s : Animal} {n wx wy x y : ℕ} (b : exactBox s wx wy)
    (outside : n ≤ x+wx ∨ n ≤ y+wy) : relEntry n s (x,y)=(0,0) := by
  have h : ¬∀ p∈s, onBoard n (p+((x,y) : P)) := by
    intro h
    rcases outside with hx|hy
    · obtain ⟨z,hz,e⟩ := b.2.1
      have q := (h z hz).2.1
      simp only [Prod.fst_add,e] at q
      omega
    · obtain ⟨z,hz,e⟩ := b.2.2
      have q := (h z hz).2.2.2
      simp only [Prod.snd_add,e] at q
      omega
  unfold relEntry
  exact if_neg (fun q => h q.1)

end HardinSingle
#print axioms HardinSingle.quadrature
