import Periodic
namespace SquareAverages

private theorem bit010000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01000100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 2 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6, h7] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01000101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 5 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h5, h6, h7] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit0100010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) : A = B := by
  rcases vals 7 with ha | hb
  · exact bit01000100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact bit01000101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem bit0100011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 4 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5, h6] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit010001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) : A = B := by
  rcases vals 6 with ha | hb
  · exact bit0100010 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact bit0100011 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem bit01000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) : A = B := by
  rcases vals 5 with ha | hb
  · exact bit010000 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact bit010001 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem bit01001000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 2 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6, h7] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit0100100100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) (h9 : a 9 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 2 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6] at eq0
  obtain ⟨r1, eq1⟩ := good 0 10 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at eq1
  obtain ⟨r2, eq2⟩ := good 0 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4] at eq2
  obtain ⟨r3, eq3⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit0100100101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) (h9 : a 9 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 7 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h7, h8, h9] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit010010010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) : A = B := by
  rcases vals 9 with ha | hb
  · exact bit0100100100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 ha
  · exact bit0100100101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 hb

private theorem bit010010011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 2 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6] at eq1
  obtain ⟨r2, eq2⟩ := good 0 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4] at eq2
  obtain ⟨r3, eq3⟩ := good 4 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5, h6, h7, h8] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01001001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) : A = B := by
  rcases vals 8 with ha | hb
  · exact bit010010010 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 ha
  · exact bit010010011 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 hb

private theorem bit0100100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) : A = B := by
  rcases vals 7 with ha | hb
  · exact bit01001000 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact bit01001001 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem bit0100101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 4 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5, h6] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit010010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) : A = B := by
  rcases vals 6 with ha | hb
  · exact bit0100100 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact bit0100101 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem bit010011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 3 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) : A = B := by
  rcases vals 5 with ha | hb
  · exact bit010010 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact bit010011 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem bit0100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) : A = B := by
  rcases vals 4 with ha | hb
  · exact bit01000 four a A B good vals h0 h1 h2 h3 ha
  · exact bit01001 four a A B good vals h0 h1 h2 h3 hb

private theorem bit0101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 1 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) : A = B := by
  rcases vals 3 with ha | hb
  · exact bit0100 four a A B good vals h0 h1 h2 ha
  · exact bit0101 four a A B good vals h0 h1 h2 hb

private theorem bit01100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 2 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit011010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 3 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01101100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 5 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h5, h6, h7] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit011011010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 6 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h6, h7, h8] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01101101100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = A) (h10 : a 10 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 8 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h8, h9, h10] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01101101101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = A) (h10 : a 10 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq0
  obtain ⟨r1, eq1⟩ := good 0 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4] at eq1
  obtain ⟨r2, eq2⟩ := good 1 10 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at eq2
  obtain ⟨r3, eq3⟩ := good 1 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit0110110110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = A) : A = B := by
  rcases vals 10 with ha | hb
  · exact bit01101101100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha
  · exact bit01101101101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb

private theorem bit0110110111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq0
  obtain ⟨r1, eq1⟩ := good 0 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4] at eq1
  obtain ⟨r2, eq2⟩ := good 0 10 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at eq2
  obtain ⟨r3, eq3⟩ := good 1 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit011011011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) : A = B := by
  rcases vals 9 with ha | hb
  · exact bit0110110110 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 ha
  · exact bit0110110111 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 hb

private theorem bit01101101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) : A = B := by
  rcases vals 8 with ha | hb
  · exact bit011011010 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 ha
  · exact bit011011011 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 hb

private theorem bit0110110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) : A = B := by
  rcases vals 7 with ha | hb
  · exact bit01101100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact bit01101101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem bit0110111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 1 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit011011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) : A = B := by
  rcases vals 6 with ha | hb
  · exact bit0110110 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact bit0110111 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem bit01101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) : A = B := by
  rcases vals 5 with ha | hb
  · exact bit011010 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact bit011011 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem bit0110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) : A = B := by
  rcases vals 4 with ha | hb
  · exact bit01100 four a A B good vals h0 h1 h2 h3 ha
  · exact bit01101 four a A B good vals h0 h1 h2 h3 hb

private theorem bit011100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 3 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit0111010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 4 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5, h6] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit0111011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 1 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit011101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = B) : A = B := by
  rcases vals 6 with ha | hb
  · exact bit0111010 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact bit0111011 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem bit01110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) : A = B := by
  rcases vals 5 with ha | hb
  · exact bit011100 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact bit011101 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem bit0111100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 4 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5, h6] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit0111101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 1 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit011110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = A) : A = B := by
  rcases vals 6 with ha | hb
  · exact bit0111100 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact bit0111101 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem bit011111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = B) : A = B := by
  obtain ⟨r0, eq0⟩ := good 0 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 0 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 1 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  omega

private theorem bit01111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) : A = B := by
  rcases vals 5 with ha | hb
  · exact bit011110 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact bit011111 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem bit0111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) : A = B := by
  rcases vals 4 with ha | hb
  · exact bit01110 four a A B good vals h0 h1 h2 h3 ha
  · exact bit01111 four a A B good vals h0 h1 h2 h3 hb

private theorem bit011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) : A = B := by
  rcases vals 3 with ha | hb
  · exact bit0110 four a A B good vals h0 h1 h2 ha
  · exact bit0111 four a A B good vals h0 h1 h2 hb

private theorem bit01 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) : A = B := by
  rcases vals 2 with ha | hb
  · exact bit010 four a A B good vals h0 h1 ha
  · exact bit011 four a A B good vals h0 h1 hb

theorem binary_constant (four : FermatFour) {a : ℕ → ℤ} (good : Good 11 a)
    (A B : ℤ) (vals : ∀ i, a i = A ∨ a i = B) (n : ℕ) : a n = a 0 := by
  have step (i : ℕ) : a i = a (i+1) := by
    let b := fun j => a (i+j)
    have gb : Good 11 b := by
      intro j k hk hK
      simpa [b, Nat.add_assoc] using good (i+j) k hk hK
    rcases vals i with s | s <;> rcases vals (i+1) with t | t
    · exact s.trans t.symm
    · have e := bit01 four b A B gb (fun j => vals (i+j)) (by simpa [b] using s) t
      exact s.trans (e.trans t.symm)
    · have e := bit01 four b B A gb (fun j => (vals (i+j)).symm) (by simpa [b] using s) t
      exact s.trans (e.trans t.symm)
    · exact s.trans t.symm
  induction n with
  | zero => rfl
  | succ n ih => exact (step n).symm.trans ih
#print axioms binary_constant
end SquareAverages
