import Convolution
namespace Reachable.Convolution

theorem positive_digit {B : ℕ} (a b : Finset ℕ) (base : a.card < B) (k : ℕ) :
    0 < (((∑ i ∈ a, B^i) * (∑ j ∈ b, B^j) / B^k) % B) ↔
      ∃ i ∈ a, ∃ j ∈ b, i+j = k := by
  rw [packed_sumset _ _ base,Finset.card_pos]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨ha,hl,hb⟩ := Finset.mem_filter.mp hi
    exact ⟨i,ha,k-i,hb,by omega⟩
  · rintro ⟨i,ha,j,hb,rfl⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨ha,by omega,by simpa using hb⟩⟩

/-- Fixed positive denominators d and e. One packed product decides exactly
which rationals of the form k/(d*e) occur as sums from these numerator sets. -/
theorem rational_block {B d e : ℕ} (a b : Finset ℕ) (base : a.card < B)
    (hd : 0 < d) (he : 0 < e) (k : ℕ) :
    let u := a.image (fun n => n*e)
    let v := b.image (fun n => n*d)
    0 < (((∑ i ∈ u, B^i) * (∑ j ∈ v, B^j) / B^k) % B) ↔
    ∃ i ∈ a, ∃ j ∈ b, (i : ℚ)/d + (j : ℚ)/e = (k : ℚ)/(d*e) := by
  dsimp only
  rw [positive_digit _ _ (lt_of_le_of_lt Finset.card_image_le base)]
  have dz : (0:ℚ) < d := by exact_mod_cast hd
  have ez : (0:ℚ) < e := by exact_mod_cast he
  have add_eq (i j : ℕ) : (i : ℚ)/d + (j:ℚ)/e = (k:ℚ)/(d*e) ↔ i*e + j*d = k := by
    field_simp
    norm_cast
    simp [Nat.mul_comm d j]
  constructor
  · rintro ⟨_,hx,_,hy,h⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i,hi,j,hj,(add_eq i j).mpr h⟩
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨_,Finset.mem_image_of_mem _ hi,_,Finset.mem_image_of_mem _ hj,(add_eq i j).mp h⟩
end Reachable.Convolution
#print axioms Reachable.Convolution.rational_block
