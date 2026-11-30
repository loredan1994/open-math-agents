import Unconditional
namespace SquareAverages

private theorem window00000000000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = A) (h9 : a 9 = A) (h10 : a 10 = A) : ∀ i < 11, a i = A := by
  intro i hi
  interval_cases i <;> assumption

private theorem window00000000001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = A) (h9 : a 9 = A) (h10 : a 10 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 5 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h5, h6, h7, h8, h9, h10] at eq1
  obtain ⟨r2, eq2⟩ := good 8 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h8, h9, h10] at eq2
  obtain ⟨r3, eq3⟩ := good 9 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h9, h10] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0000000000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = A) (h9 : a 9 = A) : ∀ i < 11, a i = A := by
  rcases vals 10 (by decide) with ha | hb
  · exact window00000000000 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha
  · exact window00000000001 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb

private theorem window0000000001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = A) (h9 : a 9 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 4 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5, h6, h7, h8, h9] at eq1
  obtain ⟨r2, eq2⟩ := good 7 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h7, h8, h9] at eq2
  obtain ⟨r3, eq3⟩ := good 8 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h8, h9] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window000000000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = A) : ∀ i < 11, a i = A := by
  rcases vals 9 (by decide) with ha | hb
  · exact window0000000000 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 ha
  · exact window0000000001 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 hb

private theorem window000000001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 3 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5, h6, h7, h8] at eq1
  obtain ⟨r2, eq2⟩ := good 6 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h6, h7, h8] at eq2
  obtain ⟨r3, eq3⟩ := good 7 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h7, h8] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window00000000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) : ∀ i < 11, a i = A := by
  rcases vals 8 (by decide) with ha | hb
  · exact window000000000 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 ha
  · exact window000000001 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 hb

private theorem window00000001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 2 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6, h7] at eq1
  obtain ⟨r2, eq2⟩ := good 5 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h5, h6, h7] at eq2
  obtain ⟨r3, eq3⟩ := good 6 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h6, h7] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0000000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = A) : ∀ i < 11, a i = A := by
  rcases vals 7 (by decide) with ha | hb
  · exact window00000000 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact window00000001 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem window0000001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) (h6 : a 6 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 1 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6] at eq1
  obtain ⟨r2, eq2⟩ := good 4 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5, h6] at eq2
  obtain ⟨r3, eq3⟩ := good 5 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h5, h6] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window000000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
  rcases vals 6 (by decide) with ha | hb
  · exact window0000000 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact window0000001 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem window000001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5] at eq1
  obtain ⟨r2, eq2⟩ := good 3 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 4 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4, h5] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window00000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window000000 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window000001 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window000010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5] at eq1
  obtain ⟨r2, eq2⟩ := good 2 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4] at eq2
  obtain ⟨r3, eq3⟩ := good 3 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window000011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 2 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4] at eq1
  obtain ⟨r2, eq2⟩ := good 3 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 4 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h4] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window00001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window000010 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window000011 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window0000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = A) : ∀ i < 11, a i = A := by
  rcases vals 4 (by decide) with ha | hb
  · exact window00000 four a A B good vals h0 h1 h2 h3 ha
  · exact window00001 four a A B good vals h0 h1 h2 h3 hb

private theorem window000100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5] at eq1
  obtain ⟨r2, eq2⟩ := good 1 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3] at eq2
  obtain ⟨r3, eq3⟩ := good 2 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window000101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 1 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3] at eq1
  obtain ⟨r2, eq2⟩ := good 3 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 3 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window00010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = B) (h4 : a 4 = A) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window000100 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window000101 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window00011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = B) (h4 : a 4 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 1 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3] at eq1
  obtain ⟨r2, eq2⟩ := good 2 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4] at eq2
  obtain ⟨r3, eq3⟩ := good 3 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) (h3 : a 3 = B) : ∀ i < 11, a i = A := by
  rcases vals 4 (by decide) with ha | hb
  · exact window00010 four a A B good vals h0 h1 h2 h3 ha
  · exact window00011 four a A B good vals h0 h1 h2 h3 hb

private theorem window000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = A) : ∀ i < 11, a i = A := by
  rcases vals 3 (by decide) with ha | hb
  · exact window0000 four a A B good vals h0 h1 h2 ha
  · exact window0001 four a A B good vals h0 h1 h2 hb

private theorem window001000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window001001000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = A) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 3 6 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h3, h4, h5, h6, h7, h8] at eq1
  obtain ⟨r2, eq2⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq2
  obtain ⟨r3, eq3⟩ := good 1 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0010010010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = B) (h9 : a 9 = A) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4] at eq0
  obtain ⟨r1, eq1⟩ := good 0 10 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at eq1
  obtain ⟨r2, eq2⟩ := good 1 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 1 2 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0010010011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = B) (h9 : a 9 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4] at eq1
  obtain ⟨r2, eq2⟩ := good 1 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 5 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h5, h6, h7, h8, h9] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window001001001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) (h8 : a 8 = B) : ∀ i < 11, a i = A := by
  rcases vals 9 (by decide) with ha | hb
  · exact window0010010010 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 ha
  · exact window0010010011 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 hb

private theorem window00100100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) : ∀ i < 11, a i = A := by
  rcases vals 8 (by decide) with ha | hb
  · exact window001001000 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 ha
  · exact window001001001 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 hb

private theorem window00100101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 5 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h5, h6, h7] at eq2
  obtain ⟨r3, eq3⟩ := good 2 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0010010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) : ∀ i < 11, a i = A := by
  rcases vals 7 (by decide) with ha | hb
  · exact window00100100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact window00100101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem window0010011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4] at eq1
  obtain ⟨r2, eq2⟩ := good 1 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5] at eq2
  obtain ⟨r3, eq3⟩ := good 2 5 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4, h5, h6] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window001001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
  rcases vals 6 (by decide) with ha | hb
  · exact window0010010 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact window0010011 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem window00100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window001000 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window001001 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window00101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 2 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2, h3, h4] at eq2
  obtain ⟨r3, eq3⟩ := good 2 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = A) : ∀ i < 11, a i = A := by
  rcases vals 4 (by decide) with ha | hb
  · exact window00100 four a A B good vals h0 h1 h2 h3 ha
  · exact window00101 four a A B good vals h0 h1 h2 h3 hb

private theorem window0011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) (h3 : a 3 = B) : ∀ i < 11, a i = A := by
  obtain ⟨r0, eq0⟩ := good 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0] at eq0
  obtain ⟨r1, eq1⟩ := good 0 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h0, h1, h2] at eq1
  obtain ⟨r2, eq2⟩ := good 1 3 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h1, h2, h3] at eq2
  obtain ⟨r3, eq3⟩ := good 2 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, h2] at eq3
  have hfirst : r0^2+r2^2=2*r1^2 := by omega
  have hsecond : r1^2+r3^2=2*r2^2 := by omega
  have := four r0 r1 r2 r3 hfirst hsecond
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) (h2 : a 2 = B) : ∀ i < 11, a i = A := by
  rcases vals 3 (by decide) with ha | hb
  · exact window0010 four a A B good vals h0 h1 h2 ha
  · exact window0011 four a A B good vals h0 h1 h2 hb

private theorem window00 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = A) : ∀ i < 11, a i = A := by
  rcases vals 2 (by decide) with ha | hb
  · exact window000 four a A B good vals h0 h1 ha
  · exact window001 four a A B good vals h0 h1 hb

private theorem window010000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01000100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01000101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0100010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) : ∀ i < 11, a i = A := by
  rcases vals 7 (by decide) with ha | hb
  · exact window01000100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact window01000101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem window0100011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window010001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
  rcases vals 6 (by decide) with ha | hb
  · exact window0100010 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact window0100011 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem window01000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = A) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window010000 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window010001 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window01001000 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0100100100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) (h9 : a 9 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0100100101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) (h9 : a 9 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window010010010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) : ∀ i < 11, a i = A := by
  rcases vals 9 (by decide) with ha | hb
  · exact window0100100100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 ha
  · exact window0100100101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 hb

private theorem window010010011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01001001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) (h7 : a 7 = B) : ∀ i < 11, a i = A := by
  rcases vals 8 (by decide) with ha | hb
  · exact window010010010 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 ha
  · exact window010010011 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 hb

private theorem window0100100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) : ∀ i < 11, a i = A := by
  rcases vals 7 (by decide) with ha | hb
  · exact window01001000 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact window01001001 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem window0100101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window010010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
  rcases vals 6 (by decide) with ha | hb
  · exact window0100100 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact window0100101 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem window010011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01001 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) (h4 : a 4 = B) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window010010 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window010011 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window0100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = A) : ∀ i < 11, a i = A := by
  rcases vals 4 (by decide) with ha | hb
  · exact window01000 four a A B good vals h0 h1 h2 h3 ha
  · exact window01001 four a A B good vals h0 h1 h2 h3 hb

private theorem window0101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) (h3 : a 3 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = A) : ∀ i < 11, a i = A := by
  rcases vals 3 (by decide) with ha | hb
  · exact window0100 four a A B good vals h0 h1 h2 ha
  · exact window0101 four a A B good vals h0 h1 h2 hb

private theorem window01100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window011010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01101100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window011011010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01101101100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = A) (h10 : a 10 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01101101101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = A) (h10 : a 10 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0110110110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = A) : ∀ i < 11, a i = A := by
  rcases vals 10 (by decide) with ha | hb
  · exact window01101101100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha
  · exact window01101101101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hb

private theorem window0110110111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) (h9 : a 9 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window011011011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) (h8 : a 8 = B) : ∀ i < 11, a i = A := by
  rcases vals 9 (by decide) with ha | hb
  · exact window0110110110 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 ha
  · exact window0110110111 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 h8 hb

private theorem window01101101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) (h7 : a 7 = B) : ∀ i < 11, a i = A := by
  rcases vals 8 (by decide) with ha | hb
  · exact window011011010 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 ha
  · exact window011011011 four a A B good vals h0 h1 h2 h3 h4 h5 h6 h7 hb

private theorem window0110110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = A) : ∀ i < 11, a i = A := by
  rcases vals 7 (by decide) with ha | hb
  · exact window01101100 four a A B good vals h0 h1 h2 h3 h4 h5 h6 ha
  · exact window01101101 four a A B good vals h0 h1 h2 h3 h4 h5 h6 hb

private theorem window0110111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) (h6 : a 6 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window011011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
  rcases vals 6 (by decide) with ha | hb
  · exact window0110110 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact window0110111 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem window01101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) (h4 : a 4 = B) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window011010 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window011011 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window0110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = A) : ∀ i < 11, a i = A := by
  rcases vals 4 (by decide) with ha | hb
  · exact window01100 four a A B good vals h0 h1 h2 h3 ha
  · exact window01101 four a A B good vals h0 h1 h2 h3 hb

private theorem window011100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0111010 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0111011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = B) (h6 : a 6 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window011101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
  rcases vals 6 (by decide) with ha | hb
  · exact window0111010 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact window0111011 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem window01110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = A) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window011100 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window011101 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window0111100 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = A) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window0111101 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = A) (h6 : a 6 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window011110 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = A) : ∀ i < 11, a i = A := by
  rcases vals 6 (by decide) with ha | hb
  · exact window0111100 four a A B good vals h0 h1 h2 h3 h4 h5 ha
  · exact window0111101 four a A B good vals h0 h1 h2 h3 h4 h5 hb

private theorem window011111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) (h5 : a 5 = B) : ∀ i < 11, a i = A := by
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
  have hab : A = B := by omega
  intro i hi
  rcases vals i hi with t | t
  · exact t
  · exact t.trans hab.symm

private theorem window01111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) (h4 : a 4 = B) : ∀ i < 11, a i = A := by
  rcases vals 5 (by decide) with ha | hb
  · exact window011110 four a A B good vals h0 h1 h2 h3 h4 ha
  · exact window011111 four a A B good vals h0 h1 h2 h3 h4 hb

private theorem window0111 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) (h3 : a 3 = B) : ∀ i < 11, a i = A := by
  rcases vals 4 (by decide) with ha | hb
  · exact window01110 four a A B good vals h0 h1 h2 h3 ha
  · exact window01111 four a A B good vals h0 h1 h2 h3 hb

private theorem window011 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) (h2 : a 2 = B) : ∀ i < 11, a i = A := by
  rcases vals 3 (by decide) with ha | hb
  · exact window0110 four a A B good vals h0 h1 h2 ha
  · exact window0111 four a A B good vals h0 h1 h2 hb

private theorem window01 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) (h1 : a 1 = B) : ∀ i < 11, a i = A := by
  rcases vals 2 (by decide) with ha | hb
  · exact window010 four a A B good vals h0 h1 ha
  · exact window011 four a A B good vals h0 h1 hb

private theorem window0 (four : FermatFour) (a : ℕ → ℤ) (A B : ℤ) (good : Good 11 a) (vals : ∀ i < 11, a i = A ∨ a i = B) (h0 : a 0 = A) : ∀ i < 11, a i = A := by
  rcases vals 1 (by decide) with ha | hb
  · exact window00 four a A B good vals h0 ha
  · exact window01 four a A B good vals h0 hb

def Flat (a : ℕ → ℤ) (s : ℕ) := ∀ j < 11, a (s+j) = a s

theorem flat_of_two {a : ℕ → ℤ} (g : Good 11 a) (s : ℕ) (A B : ℤ)
    (v : ∀ j < 11, a (s+j) = A ∨ a (s+j) = B) : Flat a s := by
  let b := fun j => a (s+j)
  have gb : Good 11 b := by
    intro n k hk hK
    simpa [b, Nat.add_assoc] using g (s+n) k hk hK
  obtain h | h := v 0 (by decide) <;> simp only [Nat.add_zero] at h
  · intro j hj
    exact (window0 fermatFour_proved b A B gb v (by simpa [b] using h) j hj).trans h.symm
  · intro j hj
    exact (window0 fermatFour_proved b B A gb (fun i hi => (v i hi).symm)
      (by simpa [b] using h) j hj).trans h.symm

theorem flat_shift {a : ℕ → ℤ} (g : Good 11 a) (s : ℕ) : Flat a s ↔ Flat a (s+1) := by
  constructor
  · intro h
    apply flat_of_two g (s+1) (a s) (a (s+11))
    intro j hj
    by_cases small : j+1 < 11
    · exact Or.inl (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j+1) small)
    · right
      congr 1 <;> omega
  · intro h
    apply flat_of_two g s (a s) (a (s+1))
    intro j hj
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      exact Or.inr (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h j (by omega))

theorem constant_of_one_binary_window {a : ℕ → ℤ} (g : Good 11 a)
    (w : ∃ s A B, ∀ j < 11, a (s+j) = A ∨ a (s+j) = B) (n : ℕ) : a n = a 0 := by
  obtain ⟨s,A,B,v⟩ := w
  have chain (i : ℕ) : Flat a 0 ↔ Flat a i := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih.trans (flat_shift g i)
  have base := (chain s).mpr (flat_of_two g s A B v)
  induction n with
  | zero => rfl
  | succ n ih => exact ((chain n).mp base 1 (by decide)).trans ih

#print axioms constant_of_one_binary_window
end SquareAverages

