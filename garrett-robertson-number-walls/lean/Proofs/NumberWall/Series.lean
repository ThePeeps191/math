import Proofs.NumberWall.Recursion

set_option linter.style.header false

/-!
  The series (Section 1 of PROOF.md): the sequence `a`, and Lemma 0, `f = x (1 + f^2 + f^4)`.

  Instead of Lagrange inversion we use Lucas' theorem.  With
  `V s m = (-1)^m C(4m+s, m) mod 3`  (`s = 0, 1, 2`) Lucas gives the closed system
  `V s (3m+r) = κ r s * V r m`.  On the other hand, if `S = 1 - y S^4` then
  `(S, S^2, S^3)` solves the corresponding system of Frobenius functional equations.
  Hence the coefficients of `S^(s+1)` are `V s`.
-/

namespace NumberWall

open PowerSeries

/-- **The sequence** of the theorem: `a_{2m} = (-1)^m C(4m+1, m) mod 3`, `a_{2m+1} = 0`. -/
def a (n : ℕ) : ZMod 3 :=
  if n % 2 = 0 then (-1) ^ (n / 2) * (Nat.choose (4 * (n / 2) + 1) (n / 2) : ZMod 3) else 0

lemma a_even (m : ℕ) : a (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3) := by
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  rw [a, ite_eq_left h1, h2]

lemma a_odd (m : ℕ) : a (2 * m + 1) = 0 := by
  have h1 : ¬ (2 * m + 1) % 2 = 0 := by omega
  rw [a, ite_eq_right h1]

/-! ### The Lucas recursion -/

/-- `V s m = (-1)^m C(4m+s, m)` in `F_3`. -/
def V (s m : ℕ) : F := (-1) ^ m * (Nat.choose (4 * m + s) m : F)

/-- The transition coefficient. -/
def κ (r s : ℕ) : F := if r + s ≤ 2 then (-1) ^ r * (Nat.choose (r + s) r : F) else 0

lemma V_one (m : ℕ) : V 1 m = a (2 * m) := by rw [a_even]; rfl

lemma V_zero_right (s : ℕ) : V s 0 = 1 := by simp [V]

lemma choose_lucas (m r s : ℕ) (hr : r < 3) (hs : s < 3) :
    ((Nat.choose (4 * (3 * m + r) + s) (3 * m + r) : ℕ) : F)
      = if r + s ≤ 2 then (Nat.choose (r + s) r : F) * (Nat.choose (4 * m + r) m : F) else 0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
    (n := 4 * (3 * m + r) + s) (k := 3 * m + r)
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [h', Nat.cast_mul]
  have e1 : (3 * m + r) % 3 = r := by omega
  have e2 : (3 * m + r) / 3 = m := by omega
  have e3 : (4 * (3 * m + r) + s) % 3 = (r + s) % 3 := by omega
  rw [e1, e2, e3]
  split_ifs with hle
  · have e4 : (r + s) % 3 = r + s := by omega
    have e5 : (4 * (3 * m + r) + s) / 3 = 4 * m + r := by omega
    rw [e4, e5]
  · have e4 : (r + s) % 3 < r := by omega
    rw [Nat.choose_eq_zero_of_lt e4, Nat.cast_zero, zero_mul]

lemma V_rec (m r s : ℕ) (hr : r < 3) (hs : s < 3) : V s (3 * m + r) = κ r s * V r m := by
  have hsign : ((-1 : F)) ^ (3 * m + r) = (-1) ^ m * (-1) ^ r := by
    have h3 : (-1 : F) ^ 3 = -1 := by decide
    rw [pow_add, pow_mul, h3]
  unfold V κ
  rw [choose_lucas m r s hr hs, hsign]
  split_ifs
  · ring
  · ring

/-! ### The algebraic series `S = 1 - y S^4` -/

theorem exists_S : ∃ S : F⟦X⟧, S = 1 - X * S ^ 4 := by
  -- Hensel's lemma applied to the monic polynomial `Z^4 - Z^3 - y`; then `S = Z⁻¹`.
  let I : Ideal F⟦X⟧ := Ideal.span {X}
  let g : Polynomial F⟦X⟧ := Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.C X
  have hmonic : g.Monic := by
    have e : g = Polynomial.X ^ 4 - (Polynomial.X ^ 3 + Polynomial.C X) := by
      simp only [g]; ring
    rw [e]
    apply Polynomial.monic_X_pow_sub
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_X_pow]
      exact_mod_cast Nat.lt_succ_self 3
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_succ 3)
  have h1 : g.eval 1 ∈ I := by
    have : g.eval 1 = -X := by simp [g]
    rw [this]
    exact neg_mem (Ideal.mem_span_singleton_self _)
  have h2 : IsUnit (Ideal.Quotient.mk I (g.derivative.eval 1)) := by
    have : g.derivative.eval 1 = 1 := by
      simp only [g, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      push_cast
      ring
    rw [this, map_one]
    exact isUnit_one
  obtain ⟨Z, hZ, hZ1⟩ := HenselianRing.is_henselian (I := I) g hmonic 1 h1 h2
  have hZroot : Z ^ 4 - Z ^ 3 - X = 0 := by
    have := hZ
    simpa [Polynomial.IsRoot, g] using this
  have hZc : constantCoeff Z = 1 := by
    have : X ∣ Z - 1 := Ideal.mem_span_singleton.mp hZ1
    have h0 := X_dvd_iff.mp this
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hZne : constantCoeff Z ≠ 0 := by rw [hZc]; exact one_ne_zero
  refine ⟨Z⁻¹, ?_⟩
  have hinv : Z * Z⁻¹ = 1 := PowerSeries.mul_inv_cancel Z hZne
  have h4 : (Z * Z⁻¹) ^ 4 = 1 := by rw [hinv, one_pow]
  have h5 : (Z * Z⁻¹) ^ 3 = 1 := by rw [hinv, one_pow]
  linear_combination -((Z⁻¹) ^ 4) * hZroot + h4 - Z⁻¹ * h5

/-- The unique power series with `S = 1 - y S^4`. -/
noncomputable def S : F⟦X⟧ := Classical.choose exists_S

lemma S_eq : S = 1 - X * S ^ 4 := Classical.choose_spec exists_S

lemma constantCoeff_S : constantCoeff S = 1 := by
  rw [S_eq]; simp

lemma three_eq_zero_ps : (3 : F⟦X⟧) = 0 := by
  have h : ((3 : ℕ) : F⟦X⟧) = 0 := by
    rw [← map_natCast (C : F →+* F⟦X⟧), show ((3 : ℕ) : F) = 0 from rfl, map_zero]
  simpa using h

/-! ### The Frobenius system -/

lemma expand_three (g : F⟦X⟧) : expand 3 three_ne_zero g = g ^ 3 := by
  have := FiniteField.PowerSeries.expand_card (K := F) g
  simpa [ZMod.card] using this

lemma sys0 : S = S ^ 3 - X * S ^ 6 + X ^ 2 * S ^ 9 := by
  have h3 := three_eq_zero_ps
  have h : X * S ^ 4 = 1 - S := by
    linear_combination (1 : F⟦X⟧) * S_eq
  -- `1 = S^2 - y S^5 + y^2 S^8`
  have key : S ^ 2 - X * S ^ 5 + (X * S ^ 4) ^ 2 = 1 := by
    have e : X * S ^ 5 = S * (X * S ^ 4) := by ring
    rw [e, h]
    linear_combination (S ^ 2 - S) * h3
  linear_combination (-S) * key

lemma sys1 : S ^ 2 = S ^ 3 + X * S ^ 6 := by
  linear_combination -(S ^ 2) * S_eq

/-- The system in one formula: `S^(s+1) = Σ_{r<3} κ r s · y^r · (S^(r+1))^3`. -/
lemma sys (s : ℕ) (hs : s < 3) :
    S ^ (s + 1)
      = ∑ r ∈ Finset.range 3, C (κ r s) * (X ^ r * expand 3 three_ne_zero (S ^ (r + 1))) := by
  have h3 := three_eq_zero_ps
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, expand_three]
  have k00 : κ 0 0 = 1 := by decide
  have k10 : κ 1 0 = -1 := by decide
  have k20 : κ 2 0 = 1 := by decide
  have k01 : κ 0 1 = 1 := by decide
  have k11 : κ 1 1 = 1 := by decide
  have k21 : κ 2 1 = 0 := by decide
  have k02 : κ 0 2 = 1 := by decide
  have k12 : κ 1 2 = 0 := by decide
  have k22 : κ 2 2 = 0 := by decide
  interval_cases s
  · simp only [k00, k10, k20, map_one, map_neg, pow_zero, one_mul, zero_add, pow_one]
    linear_combination sys0
  · simp only [k01, k11, k21, map_one, map_zero, pow_zero, one_mul, zero_mul, add_zero,
      pow_one, Nat.reduceAdd]
    linear_combination sys1
  · simp only [k02, k12, k22, map_one, map_zero, pow_zero, one_mul, zero_mul, add_zero,
      pow_one, Nat.reduceAdd]

lemma coeff_three_mul_add (g : F⟦X⟧) (m r i : ℕ) (hr : r < 3) (hi : i < 3) :
    coeff (3 * m + r) (X ^ i * expand 3 three_ne_zero g) = if i = r then coeff m g else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : i = r
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by omega)]
    have : 3 * m + i - i = 3 * m := by omega
    rw [this, coeff_expand_mul]
  · rw [ite_eq_right h]
    split_ifs with hle
    · apply coeff_expand_of_not_dvd
      omega
    · rfl

lemma coeff_S_rec (m r s : ℕ) (hr : r < 3) (hs : s < 3) :
    coeff (3 * m + r) (S ^ (s + 1)) = κ r s * coeff m (S ^ (r + 1)) := by
  conv_lhs => rw [sys s hs]
  rw [map_sum, Finset.sum_eq_single r]
  · rw [coeff_C_mul, coeff_three_mul_add _ _ _ _ hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [coeff_C_mul, coeff_three_mul_add _ _ _ _ hr (Finset.mem_range.mp hi), ite_eq_right hir,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h

/-- The coefficients of `S^(s+1)` are `(-1)^m C(4m+s, m) mod 3`. -/
theorem coeff_S_pow (m : ℕ) : ∀ s < 3, coeff m (S ^ (s + 1)) = V s m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_S, one_pow, V_zero_right]
    · have e : m = 3 * (m / 3) + m % 3 := by omega
      have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hlt : m / 3 < m := Nat.div_lt_self hm (by norm_num)
      rw [e, coeff_S_rec _ _ _ hr hs, V_rec _ _ _ hr hs, ih _ hlt _ hr]

/-! ### Lemma 0 -/

/-- `f = Σ_{n ≥ 0} a_n x^(n+1)`. -/
noncomputable def f : F⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else a (n - 1)

@[simp] lemma coeff_f_succ (n : ℕ) : coeff (n + 1) f = a n := by
  simp [f]

@[simp] lemma coeff_f_zero : coeff 0 f = 0 := by
  simp [f]

lemma constantCoeff_f : constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_f_zero]

lemma f_eq_expand : f = X * expand 2 two_ne_zero (S ^ 2) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_f_succ, coeff_succ_X_mul]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [coeff_expand_mul, coeff_S_pow m 1 (by norm_num), V_one]
    · rw [coeff_expand_of_not_dvd _ _ _ (by omega), a_odd]

/-- **Lemma 0**: `f = x (1 + f^2 + f^4)`. -/
theorem f_equation : f = X * (1 + f ^ 2 + f ^ 4) := by
  have h3 := three_eq_zero_ps
  have hg : S ^ 2 = 1 + X * (S ^ 2) ^ 2 + X ^ 2 * (S ^ 2) ^ 4 := by
    have h : S = 1 - X * S ^ 4 := S_eq
    have : S ^ 2 = (1 - X * S ^ 4) ^ 2 := by rw [← h]
    linear_combination this + (-(X * S ^ 4)) * h3
  have hG := congrArg (expand 2 two_ne_zero) hg
  simp only [map_add, map_one, map_mul, map_pow, expand_X] at hG
  have hf : f = X * (expand 2 two_ne_zero S) ^ 2 := by rw [f_eq_expand, map_pow]
  rw [hf]
  linear_combination (X : F⟦X⟧) * hG

end NumberWall
