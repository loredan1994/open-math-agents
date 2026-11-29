import Normalize
/-! Turning the twelve allowed lattice displacements into board paths of at most two steps. -/
open Finset HardinGrow OMA.S_oeis_a146126
open private SquareWindows.linked from OMAReductions.R_oeis_a146126_R1
namespace HardinLattice

theorem line_link {n : ℕ} (f : Fin n → Cell n)
    (adj : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → Adj (f i) (f j))
    (x y : Fin n) (h₁ : x.val ≤ y.val+2) (h₂ : y.val ≤ x.val+2) : SquareWindows.linked (f x) (f y) := by
  by_cases eq : x = y
  · exact Or.inl (congrArg f eq)
  by_cases h : x.val+1=y.val ∨ y.val+1=x.val
  · exact Or.inr (Or.inl (adj x y h))
  have neq : x.val ≠ y.val := fun h => eq (Fin.ext h)
  by_cases lt : x.val < y.val
  · let z : Fin n := ⟨x.val+1,by omega⟩
    refine Or.inr (Or.inr ⟨f z,adj x z (Or.inl rfl),adj z y (Or.inl ?_)⟩)
    change x.val+1+1=y.val
    omega
  · let z : Fin n := ⟨y.val+1,by omega⟩
    refine Or.inr (Or.inr ⟨f z,adj x z (Or.inr ?_),adj z y (Or.inr rfl)⟩)
    change y.val+1+1=x.val
    omega

theorem xy_jump {z : P} (h : z ∈ jumps) :
    -2 ≤ z.1 ∧ z.1 ≤ 2 ∧ -2 ≤ z.2 ∧ z.2 ≤ 2 ∧
    (z.1=0 ∨ z.2=0 ∨ ((z.1=1 ∨ z.1= -1) ∧ (z.2=1 ∨ z.2= -1))) := by
  have eq : jumps = {(0,0),(1,0),(-1,0),(0,1),(0,-1),(2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)} := by decide
  rw [eq] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide

theorem on_board_link {n} (p q : Cell n) (h : pos q-pos p ∈ jumps) : SquareWindows.linked p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨i,j⟩ := q
  obtain ⟨h₁,h₂,h₃,h₄,hxy⟩ := xy_jump h
  simp only [pos,Prod.fst_sub,Prod.snd_sub] at h₁ h₂ h₃ h₄ hxy
  rcases hxy with eq | eq | ⟨hx,hy⟩
  · have eq' : i=a := Fin.ext (by omega)
    subst i
    exact line_link (fun z => (a,z)) (fun x y h => Or.inl ⟨rfl,h⟩) b j (by omega) (by omega)
  · have eq' : j=b := Fin.ext (by omega)
    subst j
    exact line_link (fun z => (z,b)) (fun x y h => Or.inr ⟨rfl,h⟩) a i (by omega) (by omega)
  · refine Or.inr (Or.inr ⟨(a,j),Or.inl ⟨rfl,?_⟩,Or.inr ⟨rfl,?_⟩⟩)
    · change b.val+1=j.val ∨ j.val+1=b.val
      omega
    · change a.val+1=i.val ∨ i.val+1=a.val
      omega

end HardinLattice
#print axioms HardinLattice.on_board_link
