import Mathlib

namespace ReversalSixes

/-- Bounds for the next high prefixes of a solution extending an exact tiling. -/
theorem high_sandwich {x y p q P D x0 y0 m T u v z w : ℕ}
    (hD : 0 < D) (hDP : D ≤ P) (hm : 0 < m) (hT : 0 < T)
    (hx : x = p*m*T + u*T + z) (hy : y = q*m*T + v*T + w)
    (hz : z < T) (hw : w < T) (hu : u < m) (hv : v < m)
    (full : 3*x*y+2 = 2*(P*m*T)^2) (hpref : 3*p*q+2*P = 2*P^2)
    (px : x0*P ≤ p*D) (px' : p*D ≤ (x0+1)*P)
    (qy : y0*P ≤ q*D) (qy' : q*D ≤ (y0+1)*P) :
    3*(y0*u+x0*v) ≤ 2*m*D ∧
    2*m*D ≤ 3*((y0+1)*(u+1)+(x0+1)*(v+1))+5*m := by
  have hP : 0 < P := by omega
  have scale : 0 < m*T^2 := by positivity
  have prefix' := congrArg (fun a : ℕ => a*(m*T)^2) hpref
  have xl : (p*m+u)*T ≤ x := by rw [hx,add_mul]; omega
  have yl : (q*m+v)*T ≤ y := by rw [hy,add_mul]; omega
  have lowprod := Nat.mul_le_mul xl yl
  have lower : 3*(q*u+p*v)*(m*T^2) ≤ 2*P*m*(m*T^2) := by
    nlinarith only [full, prefix', lowprod, Nat.zero_le (u*v*T^2)]
  have lo : 3*(q*u+p*v) ≤ 2*P*m := Nat.le_of_mul_le_mul_right lower scale
  have xu : x < (p*m+(u+1))*T := by rw [hx,add_mul,Nat.succ_mul]; omega
  have yu : y < (q*m+(v+1))*T := by rw [hy,add_mul,Nat.succ_mul]; omega
  have hiprod := Nat.mul_lt_mul_of_lt_of_lt xu yu
  have next : 3*(x*y)+2 ≤ 3*(((p*m+(u+1))*T)*((q*m+(v+1))*T)) := by omega
  have uv := Nat.mul_le_mul (Nat.succ_le_of_lt hu) (Nat.succ_le_of_lt hv)
  have uv' := Nat.mul_le_mul_right (T^2) uv
  have upper : 2*P*m*(m*T^2) ≤ (3*(q*(u+1)+p*(v+1))+3*m)*(m*T^2) := by
    nlinarith only [full, prefix', next, uv']
  have up := Nat.le_of_mul_le_mul_right upper scale
  constructor
  · have xcap := Nat.mul_le_mul_right v px
    have ycap := Nat.mul_le_mul_right u qy
    have l := Nat.mul_le_mul_right D lo
    apply Nat.le_of_mul_le_mul_right _ hP
    nlinarith only [xcap,ycap,l]
  · have xcap := Nat.mul_le_mul_right (v+1) px'
    have ycap := Nat.mul_le_mul_right (u+1) qy'
    have l := Nat.mul_le_mul_right D up
    have mcap := Nat.mul_le_mul_left m hDP
    apply Nat.le_of_mul_le_mul_right _ hP
    nlinarith only [xcap,ycap,l,mcap,Nat.zero_le (m*P)]

/-- A full low-prefix equation removes the constant term, and the quadratic
tail vanishes modulo the next block width. -/
theorem low_divisibility {a b A B P m : ℕ} (hP : 0<P)
    (full : 3*a*b+2=2*P) (hm : m ∣ P)
    (extension : 3*(a+P*A)*(b+P*B)+2 ≡ 0 [MOD P*m]) :
    m ∣ 2+3*(b*A+a*B) := by
  have h := Nat.modEq_zero_iff_dvd.mp extension
  have eq : 3*(a+P*A)*(b+P*B)+2 =
      P*((2+3*(b*A+a*B))+3*P*A*B) := by nlinarith only [full]
  rw [eq] at h
  have total := Nat.dvd_of_mul_dvd_mul_left hP h
  have tail : m ∣ 3*P*A*B := by
    obtain ⟨k,hk⟩ := hm
    exact ⟨3*k*A*B,by rw [hk]; ring⟩
  exact (Nat.dvd_add_iff_left tail).mpr total

end ReversalSixes
