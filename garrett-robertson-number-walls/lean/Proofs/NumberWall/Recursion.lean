import Mathlib

set_option linter.style.header false

/-!
  The explicit recursion for the convergents (Section 2 of PROOF.md):
  definitions of `q n`, `p n`, `u n`, Lemma 1 (invariant and determinant),
  Lemma 2 (degrees) and Lemma 3 (matrix recursion).
-/

namespace NumberWall

open Polynomial Matrix

/-- The base field. -/
abbrev F : Type := ZMod 3

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The polynomial ring `F_3[T]` (the variable `T` is `Polynomial.X`). -/
abbrev R : Type := Polynomial F

/-- The sign `(-1)^n`, as a polynomial. -/
noncomputable def ε (n : ℕ) : R := (-1) ^ n

/-- The triple `(q_n, p_n, u_n)`. -/
noncomputable def triple : ℕ → R × R × R
  | 0 => (1, 0, 1)
  | n + 1 =>
    ( X * (triple n).1 ^ 3 - (triple n).2.1 * (triple n).1 ^ 2 - (triple n).2.1 ^ 3
        + ε n * (triple n).2.1,
      (triple n).1 ^ 3,
      (triple n).2.1 * ((triple n).1 ^ 2 - ε n) )

noncomputable def q (n : ℕ) : R := (triple n).1
noncomputable def p (n : ℕ) : R := (triple n).2.1
noncomputable def u (n : ℕ) : R := (triple n).2.2

@[simp] lemma q_zero : q 0 = 1 := rfl
@[simp] lemma p_zero : p 0 = 0 := rfl
@[simp] lemma u_zero : u 0 = 1 := rfl

lemma q_succ (n : ℕ) :
    q (n + 1) = X * q n ^ 3 - p n * q n ^ 2 - p n ^ 3 + ε n * p n := rfl
lemma p_succ (n : ℕ) : p (n + 1) = q n ^ 3 := rfl
lemma u_succ (n : ℕ) : u (n + 1) = p n * (q n ^ 2 - ε n) := rfl

@[simp] lemma ε_zero : ε 0 = 1 := by simp [ε]
lemma ε_succ (n : ℕ) : ε (n + 1) = - ε n := by simp [ε, pow_succ]
lemma ε_sq (n : ℕ) : ε n ^ 2 = 1 := by
  unfold ε; rw [← pow_mul, mul_comm, pow_mul]; simp
lemma ε_cube (n : ℕ) : ε n ^ 3 = ε n := by
  rw [pow_succ, ε_sq, one_mul]

lemma three_eq_zero : (3 : R) = 0 := by
  have h : ((3 : ℕ) : R) = 0 := CharP.cast_eq_zero R 3
  simpa using h

/-- `w_n = q_n^2 - p_n^2 - ε_n`. -/
noncomputable def w (n : ℕ) : R := q n ^ 2 - p n ^ 2 - ε n

/-! ### Lemma 1 -/

/-- **Lemma 1 (i)**: `w_n^2 = T p_n q_n^3`. -/
theorem w_sq (n : ℕ) : w n ^ 2 = X * p n * q n ^ 3 := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
    have h3 : (3 : R) = 0 := three_eq_zero
    -- the formula for `q (n+1)`
    have hQ : q (n + 1) = X * q n ^ 3 - p n * w n + p n ^ 3 := by
      rw [q_succ, w]
      linear_combination (-(p n ^ 3)) * h3
    have hQ2 : q (n + 1) ^ 2 = X ^ 2 * q n ^ 6 + p n ^ 6 + w n ^ 3 + p n ^ 4 * w n := by
      rw [hQ]
      linear_combination (2 * w n - 2 * p n ^ 2) * ih
        + (p n ^ 2 * w n ^ 2 - w n ^ 3 - p n ^ 4 * w n) * h3
    -- Frobenius
    have hw3 : w n ^ 3 = q n ^ 6 - p n ^ 6 - ε n := by
      rw [w, sub_pow_char, sub_pow_char, ε_cube]; ring
    have hW : w (n + 1) = X ^ 2 * q n ^ 6 + p n ^ 4 * w n := by
      rw [w, hQ2, hw3, p_succ, ε_succ]; ring
    have hQ3 : q (n + 1) ^ 3 = X ^ 3 * q n ^ 9 - p n ^ 3 * w n ^ 3 + p n ^ 9 := by
      rw [hQ, add_pow_char, sub_pow_char]; ring
    rw [hW, p_succ, hQ3]
    linear_combination
      (-(5 * p n ^ 2 * w n ^ 3 + 2 * p n ^ 2 * w n * (X * p n * q n ^ 3 - w n ^ 2) - p n ^ 8)) * ih
        + (p n ^ 2 * w n ^ 5) * h3

/-- **Lemma 1 (ii)**: `det N_n = ε_n`, written out as `q_n u_n - p_n^2 = ε_n`. -/
theorem det_eq (n : ℕ) : q n * u n - p n ^ 2 = ε n := by
  cases n with
  | zero => simp
  | succ n =>
    have h3 : (3 : R) = 0 := three_eq_zero
    have hqp : q (n + 1) * p n = w n ^ 2 - w n * p n ^ 2 + p n ^ 4 := by
      have e1 : q (n + 1) * p n
          = X * p n * q n ^ 3 - p n ^ 2 * (q n ^ 2 + p n ^ 2 - ε n) := by
        rw [q_succ]; ring
      rw [e1, ← w_sq, w]
      linear_combination (-(p n ^ 4)) * h3
    have hqe : q n ^ 2 - ε n = w n + p n ^ 2 := by rw [w]; ring
    have hw3 : w n ^ 3 = q n ^ 6 - p n ^ 6 - ε n := by
      rw [w, sub_pow_char, sub_pow_char, ε_cube]; ring
    have e : q (n + 1) * u (n + 1) = q n ^ 6 - ε n := by
      rw [u_succ]
      calc q (n + 1) * (p n * (q n ^ 2 - ε n))
          = (q (n + 1) * p n) * (q n ^ 2 - ε n) := by ring
        _ = (w n ^ 2 - w n * p n ^ 2 + p n ^ 4) * (w n + p n ^ 2) := by rw [hqp, hqe]
        _ = w n ^ 3 + p n ^ 6 := by ring
        _ = q n ^ 6 - ε n := by rw [hw3]; ring
    rw [e, p_succ, ε_succ]; ring

/-! ### Lemma 2: degrees -/

/-- `t_n = (3^n - 1)/2`, defined by recursion. -/
def t : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * t n + 1

@[simp] lemma t_zero : t 0 = 0 := rfl
lemma t_succ (n : ℕ) : t (n + 1) = 3 * t n + 1 := rfl

lemma two_t_add_one (n : ℕ) : 2 * t n + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [t_succ, pow_succ]; omega

lemma t_eq (n : ℕ) : t n = (3 ^ n - 1) / 2 := by
  have := two_t_add_one n
  omega

lemma natDegree_ε (n : ℕ) : (ε n).natDegree = 0 := by
  unfold ε
  rcases neg_one_pow_eq_or R n with h | h <;> simp [h]

lemma ε_ne_zero (n : ℕ) : ε n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

lemma degree_ε (n : ℕ) : (ε n).degree = 0 := by
  rw [degree_eq_natDegree (ε_ne_zero n), natDegree_ε]; rfl

/-- **Lemma 2**: `deg q_n = t_n` and `deg p_n < deg q_n` (with `deg 0 = -∞`). -/
theorem degree_q_p (n : ℕ) :
    (q n).degree = (t n : WithBot ℕ) ∧ (p n).degree < (t n : WithBot ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hq, hp⟩ := ih
    have hq0 : q n ≠ 0 := by
      intro h; rw [h, degree_zero] at hq; exact (WithBot.bot_ne_coe hq)
    have hqn : (q n).natDegree = t n := natDegree_eq_of_degree_eq_some hq
    have hpn : (p n).natDegree ≤ t n := natDegree_le_of_degree_le (le_of_lt hp)
    have hqn' : (q n).natDegree ≤ t n := hqn.le
    -- the leading term
    have hlead : (X * q n ^ 3).degree = (t (n + 1) : WithBot ℕ) := by
      rw [degree_mul, degree_pow, degree_X, hq, t_succ]
      have : (3 • (t n : WithBot ℕ)) = ((3 * t n : ℕ) : WithBot ℕ) := by
        rw [nsmul_eq_mul]; norm_cast
      rw [this, add_comm]
      norm_cast
    -- the remaining terms are smaller
    have hrest : (- (p n * q n ^ 2) - p n ^ 3 + ε n * p n).degree < (t (n + 1) : WithBot ℕ) := by
      by_cases hp0 : p n = 0
      · simp [hp0]
      have hpn' : (p n).natDegree < t n := (natDegree_lt_iff_degree_lt hp0).mpr hp
      have h1 : (- (p n * q n ^ 2) - p n ^ 3 + ε n * p n).natDegree ≤ 3 * t n := by
        have a1 : (- (p n * q n ^ 2)).natDegree ≤ 3 * t n := by
          rw [natDegree_neg]
          refine le_trans natDegree_mul_le ?_
          have := natDegree_pow_le (p := q n) (n := 2)
          omega
        have a2 : (p n ^ 3).natDegree ≤ 3 * t n := by
          have := natDegree_pow_le (p := p n) (n := 3)
          omega
        have a3 : (ε n * p n).natDegree ≤ 3 * t n := by
          refine le_trans natDegree_mul_le ?_
          rw [natDegree_ε]; omega
        exact natDegree_add_le_of_degree_le (le_trans (natDegree_sub_le _ _) (max_le a1 a2)) a3
      refine lt_of_le_of_lt degree_le_natDegree ?_
      rw [t_succ]
      exact_mod_cast Nat.lt_succ_of_le h1
    constructor
    · have e : q (n + 1) = X * q n ^ 3 + (- (p n * q n ^ 2) - p n ^ 3 + ε n * p n) := by
        rw [q_succ]; ring
      rw [e, degree_add_eq_left_of_degree_lt (by rw [hlead]; exact hrest), hlead]
    · rw [p_succ, degree_pow, hq]
      have : (3 • (t n : WithBot ℕ)) = ((3 * t n : ℕ) : WithBot ℕ) := by
        rw [nsmul_eq_mul]; norm_cast
      rw [this, t_succ]
      exact_mod_cast Nat.lt_succ_self _

lemma q_ne_zero (n : ℕ) : q n ≠ 0 := by
  intro h
  have := (degree_q_p n).1
  rw [h, degree_zero] at this
  exact WithBot.bot_ne_coe this

lemma natDegree_q (n : ℕ) : (q n).natDegree = t n :=
  natDegree_eq_of_degree_eq_some (degree_q_p n).1

lemma degree_p_lt (n : ℕ) : (p n).degree < (t n : WithBot ℕ) := (degree_q_p n).2

lemma natDegree_p_le (n : ℕ) : (p n).natDegree ≤ t n :=
  natDegree_le_of_degree_le (degree_p_lt n).le

/-! ### Lemma 3: the matrix recursion -/

/-- `N_n = [[q_n, p_n], [p_n, u_n]]`. -/
noncomputable def Nmat (n : ℕ) : Matrix (Fin 2) (Fin 2) R := !![q n, p n; p n, u n]

/-- `G = [[-T, 1], [1, 0]]`. -/
noncomputable def Gmat : Matrix (Fin 2) (Fin 2) R := !![-X, 1; 1, 0]

/-- Cube every entry of a matrix (`X^(3)` in the text); this is a ring homomorphism. -/
noncomputable def cubeHom : Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) R :=
  (frobenius R 3).mapMatrix

lemma cubeHom_apply (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    cubeHom M i j = M i j ^ 3 := rfl

lemma det_Nmat (n : ℕ) : (Nmat n).det = ε n := by
  rw [Nmat, det_fin_two_of, ← det_eq]; ring

lemma det_Gmat : Gmat.det = -1 := by
  rw [Gmat, det_fin_two_of]; ring

lemma det_cubeHom (M : Matrix (Fin 2) (Fin 2) R) : (cubeHom M).det = M.det ^ 3 := by
  have := RingHom.map_det (frobenius R 3) M
  rw [frobenius_def] at this
  exact this.symm

lemma u_succ_succ_ne_zero (n : ℕ) : u (n + 2) ≠ 0 := by
  rw [u_succ]
  refine mul_ne_zero ?_ ?_
  · rw [p_succ]; exact pow_ne_zero _ (q_ne_zero n)
  · intro h
    have h' : q (n + 1) ^ 2 = ε (n + 1) := sub_eq_zero.mp h
    have := congrArg natDegree h'
    rw [natDegree_pow, natDegree_q, natDegree_ε, t_succ] at this
    omega

/-- **Lemma 3**: `N_{n+2} = N_{n+1} G N_n^(3) G N_{n+1}` for all `n ≥ 0`
(that is, `N_{m+1} = N_m G N_{m-1}^(3) G N_m` for all `m ≥ 1`). -/
theorem Nmat_rec (n : ℕ) :
    Nmat (n + 2) = Nmat (n + 1) * Gmat * cubeHom (Nmat n) * Gmat * Nmat (n + 1) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  -- the middle factor
  set H : Matrix (Fin 2) (Fin 2) R := Gmat * cubeHom (Nmat n) * Gmat with hH
  set Y : Matrix (Fin 2) (Fin 2) R := Nmat (n + 1) * H * Nmat (n + 1) with hY
  have hgoal : Nmat (n + 1) * Gmat * cubeHom (Nmat n) * Gmat * Nmat (n + 1) = Y := by
    rw [hY, hH]; simp only [Matrix.mul_assoc]
  rw [hgoal]
  have hcube : cubeHom (Nmat n) = !![q n ^ 3, p n ^ 3; p n ^ 3, u n ^ 3] := by
    ext1 i j; fin_cases i <;> fin_cases j <;> rfl
  have hHval : H = !![X ^ 2 * q n ^ 3 - 2 * X * p n ^ 3 + u n ^ 3, p n ^ 3 - X * q n ^ 3;
      p n ^ 3 - X * q n ^ 3, q n ^ 3] := by
    rw [hH, hcube, Gmat, mul_fin_two, mul_fin_two]
    congr 1
    refine Matrix.vecCons_inj.mpr ⟨?_, ?_⟩
    · refine Matrix.vecCons_inj.mpr ⟨by ring, ?_⟩
      refine Matrix.vecCons_inj.mpr ⟨by ring, rfl⟩
    · refine Matrix.vecCons_inj.mpr ⟨?_, rfl⟩
      refine Matrix.vecCons_inj.mpr ⟨by ring, ?_⟩
      refine Matrix.vecCons_inj.mpr ⟨by ring, rfl⟩
  have hH11 : H 1 1 = q n ^ 3 := by rw [hHval]; rfl
  have hH01 : H 0 1 = p n ^ 3 - X * q n ^ 3 := by rw [hHval]; rfl
  have hH10 : H 1 0 = p n ^ 3 - X * q n ^ 3 := by rw [hHval]; rfl
  have hdetH : H.det = - ε (n + 1) := by
    rw [hH, det_mul, det_mul, det_Gmat, det_cubeHom, det_Nmat, ε_cube, ε_succ]; ring
  -- `H_{12} = -(q_{n+1} + u_{n+1})`
  have hsum : q (n + 1) + u (n + 1) = X * q n ^ 3 - p n ^ 3 := by
    rw [q_succ, u_succ]; ring
  have hh01 : H 0 1 = -(q (n + 1) + u (n + 1)) := by rw [hH01, hsum]; ring
  have hh10 : H 1 0 = -(q (n + 1) + u (n + 1)) := by rw [hH10, hsum]; ring
  have hp : p (n + 1) = H 1 1 := by rw [hH11, p_succ]
  have hdetH' : H 0 0 * p (n + 1) - (q (n + 1) + u (n + 1)) ^ 2 = - ε (n + 1) := by
    rw [← hdetH, det_fin_two, hh01, hh10, hp]; ring
  have hdetN : q (n + 1) * u (n + 1) - p (n + 1) ^ 2 = ε (n + 1) := det_eq (n + 1)
  -- the entries of `Y`
  have hentry : ∀ i j, Y i j =
      (Nmat (n + 1) i 0 * H 0 0 + Nmat (n + 1) i 1 * H 1 0) * Nmat (n + 1) 0 j
      + (Nmat (n + 1) i 0 * H 0 1 + Nmat (n + 1) i 1 * H 1 1) * Nmat (n + 1) 1 j := by
    intro i j
    simp only [hY, Matrix.mul_apply, Fin.sum_univ_two]
  have hY11 : Y 1 1 = u (n + 2) := by
    rw [hentry, u_succ (n + 1)]
    simp only [Nmat, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    rw [hh01, hh10, ← hp]
    linear_combination p (n + 1) * hdetH'
  have hY01 : Y 0 1 = p (n + 2) := by
    rw [hentry, p_succ (n + 1)]
    simp only [Nmat, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    rw [hh01, hh10, ← hp]
    linear_combination q (n + 1) * hdetH' + q (n + 1) * hdetN
  have hY10 : Y 1 0 = p (n + 2) := by
    rw [hentry, p_succ (n + 1)]
    simp only [Nmat, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    rw [hh01, hh10, ← hp]
    linear_combination q (n + 1) * hdetH' + q (n + 1) * hdetN
  -- the remaining entry follows from the determinant
  have hdetY : Y.det = ε (n + 2) := by
    rw [hY, det_mul, det_mul, hdetH, det_Nmat]
    rw [ε_succ (n + 1)]
    linear_combination (-(ε (n + 1))) * ε_sq (n + 1)
  have hY00 : Y 0 0 = q (n + 2) := by
    have h1 : Y 0 0 * u (n + 2) - p (n + 2) * p (n + 2) = ε (n + 2) := by
      rw [← hdetY, det_fin_two, hY11, hY01, hY10]
    have h2 : q (n + 2) * u (n + 2) - p (n + 2) ^ 2 = ε (n + 2) := det_eq (n + 2)
    have h4 : (Y 0 0 - q (n + 2)) * u (n + 2) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.mp h4 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (u_succ_succ_ne_zero n)
  ext1 i j
  fin_cases i <;> fin_cases j
  · simpa [Nmat] using hY00.symm
  · simpa [Nmat] using hY01.symm
  · simpa [Nmat] using hY10.symm
  · simpa [Nmat] using hY11.symm

end NumberWall
