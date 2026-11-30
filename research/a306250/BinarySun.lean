import Bridge
import Binary

namespace Sun306250
open OMA.S_oeis_a306250

/-- Binary certificate on the sphere 12n+9, preserving the odd root. -/
theorem of_binary_first (n : ℕ) (u m x y : ℤ) (mod3 : m%3=1)
    (norm : x^2+y^2=125*m)
    (sphere : (6*u+1)^2+4*(125*m)=12*(n:ℤ)+9) : 0 < a n := by
  obtain ⟨z,w,H⟩ := SunBinary.binary_cover m x y norm mod3
  exact (pos_iff_spheres _).mpr (Or.inl ⟨u,z,w,by nlinarith only [H,sphere]⟩)

private theorem both_odd {u v : ℤ} (h : (u^2+v^2)%4=2) :
    u%2=1 ∧ v%2=1 := by
  have sq (x : ℤ) : x^2%4=x%2 := by
    have e : x=2*(x/2)+x%2 := by omega
    have d : x^2=4*((x/2)^2+(x/2)*(x%2))+(x%2)^2 := by
      calc x^2=(2*(x/2)+x%2)^2 := congrArg (fun t : ℤ => t^2) e
           _ = _ := by ring
    rcases (by omega : x%2=0 ∨ x%2=1) with p|p <;> rw [d,p] <;> omega
  have pu := sq u
  have pv := sq v
  rw [Int.add_emod,pu,pv] at h
  omega

/-- Binary certificate for the complementary sphere 12n+6, preserving the even root. -/
theorem of_binary_second (n w : ℕ) (m x y : ℤ) (mod3 : m%3=1)
    (norm : x^2+y^2=125*m)
    (sphere : (6*(w:ℤ)-2)^2+125*m=12*(n:ℤ)+6) : 0 < a n := by
  obtain ⟨z,t,H⟩ := SunBinary.binary_cover m x y norm mod3
  have four : ((3*(z:ℤ)+1)^2+(3*(t:ℤ)-1)^2)%4=2 := by
    rw [H]
    have key : 125*m=4*(3*n+1-(3*w-1:ℤ)^2)+2 := by nlinarith only [sphere]
    rw [key]; omega
  obtain ⟨oz,ot⟩ := both_odd four
  have zhalf : (z:ℤ)=2*((z/2:ℕ):ℤ) := by omega
  have thalf : (t:ℤ)=2*((t/2:ℕ):ℤ) := by omega
  apply (pos_iff_spheres _).mpr
  right
  refine ⟨z/2,t/2,w,?_⟩
  rw [zhalf,thalf] at H
  nlinarith only [H,sphere]

#print axioms of_binary_first
#print axioms of_binary_second
end Sun306250
