import Mathlib
namespace SunBinary

/-- Dividing a represented sum of two squares by five retains a representation. -/
theorem divide_five (m x y : ℤ) (e : x^2+y^2=5*m) :
    ∃ a b : ℤ, a^2+b^2=m := by
  have table : ∀ a b : Fin 5, ((a.val:ℤ)^2+(b.val:ℤ)^2)%5=0 →
      (2*(a.val:ℤ)+b.val)%5=0 ∨ (2*(a.val:ℤ)-b.val)%5=0 := by decide +kernel
  let slot (t : ℤ) : Fin 5 := ⟨(t%5).toNat,by omega⟩
  have val (t : ℤ) : ((slot t).val:ℤ)= t%5 := by dsimp [slot];omega
  have md (t : ℤ) : ((slot t).val:ℤ) ≡ t [ZMOD 5] := by change _%5=t%5; rw [val]; omega
  have mm := ((md x).pow 2).add ((md y).pow 2)
  have hh := table (slot x) (slot y) ((show _%5=(x^2+y^2)%5 from mm).trans (by rw [e];omega))
  simp only [val] at hh
  rcases hh with h|h
  · have ha : 5*((2*x+y)/5)=(2*x+y) := by omega
    have hb : 5*((2*y-x)/5)=(2*y-x) := by omega
    refine ⟨(2*x+y)/5,(2*y-x)/5,?_⟩
    have ea := congrArg (fun t : ℤ => t^2) ha
    have eb := congrArg (fun t : ℤ => t^2) hb
    nlinarith only [ea,eb,e]
  · have ha : 5*((2*x-y)/5)=(2*x-y) := by omega
    have hb : 5*((2*y+x)/5)=(2*y+x) := by omega
    refine ⟨(2*x-y)/5,(2*y+x)/5,?_⟩
    have ea := congrArg (fun t : ℤ => t^2) ha
    have eb := congrArg (fun t : ℤ => t^2) hb
    nlinarith only [ea,eb,e]

/-- Four choices of Gaussian factors of norm 125 force the two required positive residues. -/
theorem orient_125 (u v : ℤ) :
    ∃ z w : ℤ, 0 ≤ z ∧ 1 ≤ w ∧
    (3*z+1)^2+(3*w-1)^2=125*((3*u+1)^2+(3*v)^2) := by
  by_cases h0 : 0 ≤ ((-2)*u+(-11)*v+(-1)) ∧ 1 ≤ ((11)*u+(-2)*v+(4))
  · exact ⟨((-2)*u+(-11)*v+(-1)),((11)*u+(-2)*v+(4)),h0.1,h0.2,by ring⟩
  by_cases h1 : 0 ≤ ((-11)*u+(2)*v+(-4)) ∧ 1 ≤ ((2)*u+(11)*v+(1))
  · exact ⟨((-11)*u+(2)*v+(-4)),((2)*u+(11)*v+(1)),h1.1,h1.2,by ring⟩
  by_cases h2 : 0 ≤ ((-2)*u+(11)*v+(-1)) ∧ 1 ≤ ((11)*u+(2)*v+(4))
  · exact ⟨((-2)*u+(11)*v+(-1)),((11)*u+(2)*v+(4)),h2.1,h2.2,by ring⟩
  by_cases h3 : 0 ≤ ((-11)*u+(-2)*v+(-4)) ∧ 1 ≤ ((2)*u+(-11)*v+(1))
  · exact ⟨((-11)*u+(-2)*v+(-4)),((2)*u+(-11)*v+(1)),h3.1,h3.2,by ring⟩
  by_cases h4 : 0 ≤ ((-11)*u+(-2)*v+(-4)) ∧ 1 ≤ ((2)*u+(-11)*v+(1))
  · exact ⟨((-11)*u+(-2)*v+(-4)),((2)*u+(-11)*v+(1)),h4.1,h4.2,by ring⟩
  by_cases h5 : 0 ≤ ((-2)*u+(11)*v+(-1)) ∧ 1 ≤ ((11)*u+(2)*v+(4))
  · exact ⟨((-2)*u+(11)*v+(-1)),((11)*u+(2)*v+(4)),h5.1,h5.2,by ring⟩
  by_cases h6 : 0 ≤ ((-11)*u+(2)*v+(-4)) ∧ 1 ≤ ((2)*u+(11)*v+(1))
  · exact ⟨((-11)*u+(2)*v+(-4)),((2)*u+(11)*v+(1)),h6.1,h6.2,by ring⟩
  by_cases h7 : 0 ≤ ((-2)*u+(-11)*v+(-1)) ∧ 1 ≤ ((11)*u+(-2)*v+(4))
  · exact ⟨((-2)*u+(-11)*v+(-1)),((11)*u+(-2)*v+(4)),h7.1,h7.2,by ring⟩
  by_cases h8 : 0 ≤ ((-5)*u+(-10)*v+(-2)) ∧ 1 ≤ ((-10)*u+(5)*v+(-3))
  · exact ⟨((-5)*u+(-10)*v+(-2)),((-10)*u+(5)*v+(-3)),h8.1,h8.2,by ring⟩
  by_cases h9 : 0 ≤ ((10)*u+(-5)*v+(3)) ∧ 1 ≤ ((5)*u+(10)*v+(2))
  · exact ⟨((10)*u+(-5)*v+(3)),((5)*u+(10)*v+(2)),h9.1,h9.2,by ring⟩
  by_cases h10 : 0 ≤ ((-5)*u+(10)*v+(-2)) ∧ 1 ≤ ((-10)*u+(-5)*v+(-3))
  · exact ⟨((-5)*u+(10)*v+(-2)),((-10)*u+(-5)*v+(-3)),h10.1,h10.2,by ring⟩
  by_cases h11 : 0 ≤ ((10)*u+(5)*v+(3)) ∧ 1 ≤ ((5)*u+(-10)*v+(2))
  · exact ⟨((10)*u+(5)*v+(3)),((5)*u+(-10)*v+(2)),h11.1,h11.2,by ring⟩
  by_cases h12 : 0 ≤ ((10)*u+(5)*v+(3)) ∧ 1 ≤ ((5)*u+(-10)*v+(2))
  · exact ⟨((10)*u+(5)*v+(3)),((5)*u+(-10)*v+(2)),h12.1,h12.2,by ring⟩
  by_cases h13 : 0 ≤ ((-5)*u+(10)*v+(-2)) ∧ 1 ≤ ((-10)*u+(-5)*v+(-3))
  · exact ⟨((-5)*u+(10)*v+(-2)),((-10)*u+(-5)*v+(-3)),h13.1,h13.2,by ring⟩
  by_cases h14 : 0 ≤ ((10)*u+(-5)*v+(3)) ∧ 1 ≤ ((5)*u+(10)*v+(2))
  · exact ⟨((10)*u+(-5)*v+(3)),((5)*u+(10)*v+(2)),h14.1,h14.2,by ring⟩
  by_cases h15 : 0 ≤ ((-5)*u+(-10)*v+(-2)) ∧ 1 ≤ ((-10)*u+(5)*v+(-3))
  · exact ⟨((-5)*u+(-10)*v+(-2)),((-10)*u+(5)*v+(-3)),h15.1,h15.2,by ring⟩
  omega
#print axioms orient_125

/-- A binary sum of squares of norm 2 mod 3 and divisible by 125 always has
a representation with the sign restrictions in the first branch of A306250. -/
theorem binary_cover (m x y : ℤ) (e : x^2+y^2=125*m) (r : m%3=1) :
    ∃ z w : ℕ, (3*(z:ℤ)+1)^2+(3*(w:ℤ)-1)^2=125*m := by
  obtain ⟨a,b,ab⟩ := divide_five (25*m) x y (by linarith)
  obtain ⟨c,d,cd⟩ := divide_five (5*m) a b (by linarith)
  obtain ⟨f,g,fg⟩ := divide_five m c d (by linarith)
  have sq (t : ℤ) : (t%3)^2 ≡ t^2 [ZMOD 3] := by
    exact (show t%3 ≡ t [ZMOD 3] by change _%3=t%3;omega).pow 2
  have mods := (sq f).add (sq g)
  have h : ((f%3)^2+(g%3)^2)%3=1 :=
    (show _%3=(f^2+g^2)%3 from mods).trans (fg ▸ r)
  have residue : (f%3≠0 ∧ g%3=0) ∨ (g%3≠0 ∧ f%3=0) := by
    have ff := Int.emod_nonneg f (by decide : (3:ℤ)≠0)
    have fl := Int.emod_lt_of_pos f (by decide : 0<(3:ℤ))
    have gg := Int.emod_nonneg g (by decide : (3:ℤ)≠0)
    have gl := Int.emod_lt_of_pos g (by decide : 0<(3:ℤ))
    interval_cases (f%3) <;> interval_cases (g%3) <;> norm_num at *
  have pack (a b : ℤ) (p : a%3≠0 ∧ b%3=0) (eq : a^2+b^2=m) :
      ∃ z w : ℕ, (3*(z:ℤ)+1)^2+(3*(w:ℤ)-1)^2=125*m := by
    have find : ∃ u : ℤ, (3*u+1)^2=a^2 := by
      by_cases h : a%3=1
      · exact ⟨a/3,by rw [show 3*(a/3)+1=a by omega]⟩
      · exact ⟨(-a)/3,by rw [show 3*((-a)/3)+1= -a by omega]; ring⟩
    obtain ⟨u,hu⟩ := find
    obtain ⟨z,w,hz,hw,H⟩ := orient_125 u (b/3)
    refine ⟨z.toNat,w.toNat,?_⟩
    rw [Int.toNat_of_nonneg hz,Int.toNat_of_nonneg (by omega : 0 ≤ w),H,hu,show 3*(b/3)=b by omega,eq]
  rcases residue with fr|gr
  · exact pack f g fr fg
  · exact pack g f gr (by linarith)

#print axioms binary_cover
end SunBinary
