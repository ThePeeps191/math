import Proofs.NumberWall.Words
import Proofs.NumberWall.Series

set_option linter.style.header false

/-!
  Section 4 of PROOF.md (Lemma 6) together with the convergence statement of Lemma 4:
  the Hankel determinant `det (a_{i+j})_{i,j<N}` is nonzero iff `N` is one of the degrees
  `d k` of the convergents.

  We work in the field of Laurent series `F_3((x))`, where `x = 1/T`.
-/

namespace NumberWall

open Polynomial HahnSeries Matrix

/-- `F_3((1/T))`, realised as Laurent series in `x = 1/T`. -/
abbrev L : Type := LaurentSeries F

/-- The element `T = x⁻¹`. -/
noncomputable def Tl : L := single (-1 : ℤ) (1 : F)

/-- The embedding `F_3[T] → F_3((1/T))`. -/
noncomputable def φ : R →+* L := Polynomial.eval₂RingHom (HahnSeries.C) Tl

/-- `α = f(1/T) = Σ_{n≥0} a_n T^{-(n+1)}`. -/
noncomputable def α : L := ofPowerSeries ℤ F f

lemma φ_X : φ X = Tl := by simp [φ]

lemma φ_monomial (n : ℕ) (c : F) : φ (monomial n c) = single (-(n : ℤ)) c := by
  rw [φ, coe_eval₂RingHom, eval₂_monomial, Tl, single_pow, one_pow, C_apply, single_mul_single,
    mul_one, zero_add]
  congr 1
  simp

/-! ### Coefficients of embedded polynomials -/

lemma coeff_φ_neg (g : R) (j : ℕ) : (φ g).coeff (-(j : ℤ)) = g.coeff j := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, HahnSeries.coeff_add, hg, hh, Polynomial.coeff_add]
  | monomial n c =>
    rw [φ_monomial, coeff_monomial_apply]
    split_ifs with h
    · subst h; rw [coeff_single_same]
    · rw [coeff_single_of_ne]
      omega

lemma coeff_φ_pos (g : R) {i : ℤ} (hi : 0 < i) : (φ g).coeff i = 0 := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, HahnSeries.coeff_add, hg, hh, add_zero]
  | monomial n c =>
    rw [φ_monomial, coeff_single_of_ne]
    omega

lemma le_orderTop_φ (g : R) {m : ℕ} (h : g.natDegree ≤ m) :
    ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ (φ g).orderTop := by
  rw [le_orderTop_iff_forall]
  intro i hi
  rw [WithTop.coe_lt_coe] at hi
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
  rw [coeff_φ_neg]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma orderTop_φ {g : R} (hg : g ≠ 0) :
    (φ g).orderTop = ((-(g.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  refine le_antisymm ?_ (le_orderTop_φ g le_rfl)
  apply orderTop_le_of_coeff_ne_zero
  rw [coeff_φ_neg]
  exact leadingCoeff_ne_zero.mpr hg

/-- A polynomial whose image has positive order is zero. -/
lemma eq_zero_of_one_le_orderTop_φ {g : R} (h : ((1 : ℤ) : WithTop ℤ) ≤ (φ g).orderTop) :
    g = 0 := by
  by_contra hg
  rw [orderTop_φ hg, WithTop.coe_le_coe] at h
  omega

/-! ### The series `α` -/

lemma coeff_α_nat (n : ℕ) : α.coeff (n : ℤ) = PowerSeries.coeff n f := by
  rw [α, ofPowerSeries_apply_coeff]

lemma coeff_α_succ (n : ℕ) : α.coeff ((n : ℤ) + 1) = a n := by
  have := coeff_α_nat (n + 1)
  rw [coeff_f_succ] at this
  exact_mod_cast this

lemma coeff_α_nonpos {i : ℤ} (hi : i < 1) : α.coeff i = 0 := by
  rcases lt_or_ge i 0 with h | h
  · rw [α, ofPowerSeries_apply]
    apply embDomain_of_notMem_range
    rintro ⟨n, hn⟩
    simp at hn
    omega
  · have : i = ((0 : ℕ) : ℤ) := by simp; omega
    rw [this, coeff_α_nat, coeff_f_zero]

lemma one_le_orderTop_α : ((1 : ℤ) : WithTop ℤ) ≤ α.orderTop := by
  rw [le_orderTop_iff_forall]
  intro i hi
  rw [WithTop.coe_lt_coe] at hi
  exact coeff_α_nonpos hi

lemma Tl_mul_single_one : Tl * single (1 : ℤ) (1 : F) = 1 := by
  rw [Tl, single_mul_single, one_mul, neg_add_cancel]
  rfl

/-- `α` is a root of `X^4 + X^2 - T X + 1` (the Mills–Robbins quartic). -/
lemma α_equation : α ^ 4 + α ^ 2 - Tl * α + 1 = 0 := by
  have h := congrArg (ofPowerSeries ℤ F) f_equation
  simp only [map_mul, map_add, map_one, map_pow, ofPowerSeries_X] at h
  rw [show ofPowerSeries ℤ F f = α from rfl] at h
  have : Tl * α = 1 + α ^ 2 + α ^ 4 := by
    conv_lhs => rw [h]
    rw [← mul_assoc, Tl_mul_single_one, one_mul]
  rw [this]; ring

/-! ### Order estimates -/

lemma le_orderTop_add {x y : L} {m : WithTop ℤ} (hx : m ≤ x.orderTop) (hy : m ≤ y.orderTop) :
    m ≤ (x + y).orderTop :=
  le_trans (le_min hx hy) min_orderTop_le_orderTop_add

lemma le_orderTop_mul {x y : L} {m n : ℤ} (hx : (m : WithTop ℤ) ≤ x.orderTop)
    (hy : (n : WithTop ℤ) ≤ y.orderTop) : ((m + n : ℤ) : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add hx hy

lemma orderTop_Tl : Tl.orderTop = ((-1 : ℤ) : WithTop ℤ) :=
  orderTop_single one_ne_zero

lemma orderTop_neg_one_pow (k : ℕ) : ((-1 : L) ^ k).orderTop = 0 := by
  rcases neg_one_pow_eq_or L k with h | h
  · rw [h, orderTop_one]
  · rw [h, HahnSeries.orderTop_neg, orderTop_one]

/-- The polynomial identity coming from Lemma 1 (i). -/
lemma quartic_identity (n : ℕ) :
    p n ^ 4 + p n ^ 2 * q n ^ 2 - X * p n * q n ^ 3 + q n ^ 4
      = -1 - ε n * (q n ^ 2 - p n ^ 2) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  have h := w_sq n
  rw [w] at h
  linear_combination h + ε_sq n * (-1 : R)
    + (p n ^ 2 * q n ^ 2 + ε n * q n ^ 2 - ε n * p n ^ 2) * h3

/-- At the levels `|Ω n|` the convergent `p_n / q_n` is very close to `α`:
`deg (q_n α - p_n) ≤ -(t_n + 1)`. -/
lemma approx_level (n : ℕ) :
    (((t n : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (φ (q n) * α - φ (p n)).orderTop := by
  have hq0 : φ (q n) ≠ 0 := by
    rw [← orderTop_ne_top, orderTop_φ (q_ne_zero n)]
    exact WithTop.coe_ne_top
  have hvq : (φ (q n)).orderTop = ((-(t n : ℤ) : ℤ) : WithTop ℤ) := by
    rw [orderTop_φ (q_ne_zero n), natDegree_q]
  set β : L := φ (p n) / φ (q n) with hβ
  have hβq : φ (q n) * β = φ (p n) := mul_div_cancel₀ _ hq0
  -- `β` has positive order
  have hvβ : ((1 : ℤ) : WithTop ℤ) ≤ β.orderTop := by
    by_cases hp0 : p n = 0
    · have : β = 0 := by rw [hβ, hp0, map_zero, zero_div]
      rw [this, orderTop_zero]; exact le_top
    have hlt : (p n).natDegree < t n :=
      (natDegree_lt_iff_degree_lt hp0).mpr (degree_p_lt n)
    have h := congrArg HahnSeries.orderTop hβq
    rw [HahnSeries.orderTop_mul, hvq, orderTop_φ hp0] at h
    have hβ0 : β.orderTop ≠ ⊤ := by
      intro hc
      rw [hc, WithTop.add_top] at h
      exact WithTop.top_ne_coe h
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hβ0
    rw [← hm, ← WithTop.coe_add, WithTop.coe_inj] at h
    rw [← hm, WithTop.coe_le_coe]
    omega
  -- the value of the quartic at `β`
  have hPβ : φ (q n) ^ 4 * (β ^ 4 + β ^ 2 - Tl * β + 1)
      = φ (-1 - ε n * (q n ^ 2 - p n ^ 2)) := by
    rw [← quartic_identity]
    simp only [map_add, map_sub, map_mul, map_pow, φ_X, ← hβq]
    ring
  have hvrhs : ((-(2 * t n : ℕ) : ℤ) : WithTop ℤ)
      ≤ (φ (-1 - ε n * (q n ^ 2 - p n ^ 2))).orderTop := by
    apply le_orderTop_φ
    refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_ε, zero_add]
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [natDegree_pow, natDegree_q]
    · rw [natDegree_pow]
      exact Nat.mul_le_mul_left 2 (natDegree_p_le n)
  -- factorisation of `P(α) - P(β)`
  set Mf : L := (α + β) * (α ^ 2 + β ^ 2) + (α + β) - Tl with hMf
  have hfac : (α - β) * Mf = -(β ^ 4 + β ^ 2 - Tl * β + 1) := by
    rw [hMf]
    linear_combination α_equation
  have hvM : Mf.orderTop = ((-1 : ℤ) : WithTop ℤ) := by
    have hab : ((1 : ℤ) : WithTop ℤ) ≤ (α + β).orderTop := le_orderTop_add one_le_orderTop_α hvβ
    have hsq : ∀ x : L, ((1 : ℤ) : WithTop ℤ) ≤ x.orderTop →
        ((0 : ℤ) : WithTop ℤ) ≤ (x ^ 2).orderTop := by
      intro x hx
      rw [sq]
      refine le_trans ?_ (le_orderTop_mul hx hx)
      rw [WithTop.coe_le_coe]; norm_num
    have hrest : ((0 : ℤ) : WithTop ℤ) ≤ ((α + β) * (α ^ 2 + β ^ 2) + (α + β)).orderTop := by
      refine le_orderTop_add ?_ ?_
      · refine le_trans ?_ (le_orderTop_mul hab
          (le_orderTop_add (hsq α one_le_orderTop_α) (hsq β hvβ)))
        rw [WithTop.coe_le_coe]; norm_num
      · refine le_trans ?_ hab
        rw [WithTop.coe_le_coe]; norm_num
    have hlt : (-Tl).orderTop < ((α + β) * (α ^ 2 + β ^ 2) + (α + β)).orderTop := by
      rw [HahnSeries.orderTop_neg, orderTop_Tl]
      refine lt_of_lt_of_le ?_ hrest
      rw [WithTop.coe_lt_coe]; norm_num
    rw [hMf, sub_eq_neg_add, orderTop_add_eq_left hlt, HahnSeries.orderTop_neg, orderTop_Tl]
  -- conclude
  have hΔ : φ (q n) * α - φ (p n) = φ (q n) * (α - β) := by rw [← hβq]; ring
  have hkey : φ (q n) ^ 3 * ((φ (q n) * α - φ (p n)) * Mf)
      = -(φ (-1 - ε n * (q n ^ 2 - p n ^ 2))) := by
    rw [hΔ, ← hPβ]
    linear_combination (φ (q n)) ^ 4 * hfac
  rw [hΔ] at hkey ⊢
  by_cases h0 : φ (q n) * (α - β) = 0
  · rw [h0, orderTop_zero]; exact le_top
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr h0)
  have h := congrArg HahnSeries.orderTop hkey
  rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, pow_succ,
    pow_two, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hvq, hvM, ← hm] at h
  rw [← h] at hvrhs
  simp only [← WithTop.coe_add, WithTop.coe_le_coe] at hvrhs
  rw [← hm, WithTop.coe_le_coe]
  push_cast at hvrhs
  omega

/-- **The convergents** (Lemma 4 + best approximation): for every `k`,
`deg (Q_k α - P_k) = -d_{k+1}` exactly. -/
theorem orderTop_convergent (k : ℕ) :
    (φ (Q k) * α - φ (P k)).orderTop = ((d (k + 1) : ℤ) : WithTop ℤ) := by
  -- compare with a very good convergent `p_n / q_n`, `n = k + 2`
  set n := k + 2 with hn
  have hK : k + 1 < (Om n).length := lt_of_lt_of_le (by omega) (le_length_Om n)
  obtain ⟨C, hC0, hCdeg, hcross⟩ := cross_identity (k := k) (K := (Om n).length) (by omega)
  rw [Q_length_Om, P_length_Om] at hcross
  rw [d_length_Om] at hCdeg
  have hd1 : d (k + 1) < t n := by
    rw [← d_length_Om]; exact d_strictMono hK
  have hd0 : d k < d (k + 1) := d_strictMono (Nat.lt_succ_self k)
  have hvq : (φ (q n)).orderTop = ((-(t n : ℤ) : ℤ) : WithTop ℤ) := by
    rw [orderTop_φ (q_ne_zero n), natDegree_q]
  have hid : φ (q n) * (φ (Q k) * α - φ (P k))
      = (-1) ^ k * φ C + φ (Q k) * (φ (q n) * α - φ (p n)) := by
    have := congrArg φ hcross
    simp only [map_sub, map_mul, map_pow, map_neg, map_one] at this
    linear_combination this
  have h2 : ((-1) ^ k * φ C).orderTop = ((-(C.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, orderTop_neg_one_pow, zero_add, orderTop_φ hC0]
  have h1 : (((-(d k : ℤ)) + ((t n : ℤ) + 1) : ℤ) : WithTop ℤ)
      ≤ (φ (Q k) * (φ (q n) * α - φ (p n))).orderTop :=
    le_orderTop_mul (le_orderTop_φ _ (natDegree_Q k).le) (approx_level n)
  have hlt : ((-1) ^ k * φ C).orderTop
      < (φ (Q k) * (φ (q n) * α - φ (p n))).orderTop := by
    rw [h2]
    refine lt_of_lt_of_le ?_ h1
    rw [WithTop.coe_lt_coe]
    omega
  have h := congrArg HahnSeries.orderTop hid
  rw [HahnSeries.orderTop_mul, orderTop_add_eq_left hlt, h2, hvq] at h
  have hne : (φ (Q k) * α - φ (P k)).orderTop ≠ ⊤ := by
    intro hc
    rw [hc, WithTop.add_top] at h
    exact WithTop.top_ne_coe h
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hm, ← WithTop.coe_add, WithTop.coe_inj] at h
  rw [← hm, WithTop.coe_inj]
  omega

/-! ### Lemma 6: Hankel determinants -/

/-- The `N × N` Hankel matrix `(s_{i+j})_{0 ≤ i,j < N}` of a sequence `s`. -/
def Hankel (s : ℕ → ZMod 3) (N : ℕ) : Matrix (Fin N) (Fin N) (ZMod 3) :=
  Matrix.of fun i j => s (i.val + j.val)

/-- The polynomial with coefficient vector `x`. -/
noncomputable def vecPoly {N : ℕ} (x : Fin N → F) : R := ∑ j : Fin N, monomial (j : ℕ) (x j)

lemma coeff_vecPoly {N : ℕ} (x : Fin N → F) (j : Fin N) : (vecPoly x).coeff j = x j := by
  rw [vecPoly, finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_monomial_same]
  · intro i _ hij
    exact coeff_monomial_of_ne _ (fun h => hij (Fin.ext h.symm))
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma vecPoly_ne_zero {N : ℕ} {x : Fin N → F} (hx : x ≠ 0) : vecPoly x ≠ 0 := by
  intro h
  apply hx
  funext j
  rw [← coeff_vecPoly x j, h, Polynomial.coeff_zero, Pi.zero_apply]

lemma degree_vecPoly_lt {N : ℕ} (x : Fin N → F) : (vecPoly x).degree < (N : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [vecPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := i.isLt
  exact coeff_monomial_of_ne _ (by omega)

/-- The coefficient of `T^{-(i+1)}` in `Q α` is the `i`-th entry of `H_N x`. -/
lemma coeff_vecPoly_mul_α {N : ℕ} (x : Fin N → F) (i : Fin N) :
    (φ (vecPoly x) * α).coeff ((i : ℤ) + 1) = (Hankel a N *ᵥ x) i := by
  rw [vecPoly, map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  simp only [mulVec, dotProduct, Hankel, of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [φ_monomial]
  have e : (i : ℤ) + 1 = (((i.val + j.val : ℕ) : ℤ) + 1) + (-(j.val : ℤ)) := by
    push_cast; ring
  rw [e, coeff_single_mul_add, coeff_α_succ, mul_comm]

/-- `H_N ≠ 0` when `N` is a convergent degree. -/
theorem det_Hankel_d_ne_zero (k : ℕ) : (Hankel a (d k)).det ≠ 0 := by
  intro hdet
  obtain ⟨N, hN⟩ : ∃ N, N = d k := ⟨_, rfl⟩
  rw [← hN] at hdet
  obtain ⟨x, hx, hHx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set Qx := vecPoly x with hQx
  have hQ0 : Qx ≠ 0 := vecPoly_ne_zero hx
  have hQdeg : Qx.natDegree < N :=
    (natDegree_lt_iff_degree_lt hQ0).mpr (degree_vecPoly_lt x)
  -- the polynomial part `Rp` of `Qx α`
  set Rp : R := ∑ m ∈ Finset.range N, monomial m ((φ Qx * α).coeff (-(m : ℤ))) with hRp
  have hRcoeff : ∀ m, Rp.coeff m = if m < N then (φ Qx * α).coeff (-(m : ℤ)) else 0 := by
    intro m
    rw [hRp, finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
  have hfrac : (((N : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (φ Qx * α - φ Rp).orderTop := by
    rw [le_orderTop_iff_forall]
    intro i hi
    rw [WithTop.coe_lt_coe] at hi
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    rcases lt_or_ge 0 i with hpos | hneg
    · obtain ⟨m, hm⟩ : ∃ m : Fin N, i = (m : ℤ) + 1 :=
        ⟨⟨(i - 1).toNat, by omega⟩, by simp only; omega⟩
      rw [coeff_φ_pos Rp hpos, hm, hQx, coeff_vecPoly_mul_α, hHx, Pi.zero_apply]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -(m : ℤ) := ⟨(-i).toNat, by omega⟩
      rw [coeff_φ_neg, hRcoeff]
      split_ifs with hmN
      · rfl
      · apply coeff_eq_zero_of_lt_orderTop
        refine lt_of_lt_of_le ?_ (le_orderTop_mul (le_orderTop_φ Qx le_rfl) one_le_orderTop_α)
        rw [WithTop.coe_lt_coe]
        omega
  have hd1 : N < d (k + 1) := hN ▸ d_strictMono (Nat.lt_succ_self k)
  have hsmall : Qx * P k - Rp * Q k = 0 := by
    apply eq_zero_of_one_le_orderTop_φ
    have e : φ (Qx * P k - Rp * Q k)
        = -(φ Qx * (φ (Q k) * α - φ (P k))) + φ (Q k) * (φ Qx * α - φ Rp) := by
      rw [map_sub, map_mul, map_mul]; ring
    rw [e]
    refine le_orderTop_add ?_ ?_
    · rw [HahnSeries.orderTop_neg]
      refine le_trans ?_ (le_orderTop_mul (le_orderTop_φ Qx le_rfl)
        (orderTop_convergent k).ge)
      rw [WithTop.coe_le_coe]
      omega
    · refine le_trans ?_ (le_orderTop_mul (le_orderTop_φ (Q k) (natDegree_Q k).le) hfrac)
      rw [WithTop.coe_le_coe]
      omega
  have hdvd : Q k ∣ Qx * P k := by
    rw [sub_eq_zero.mp hsmall]
    exact dvd_mul_left _ _
  have hdvd' : Q k ∣ Qx := (isCoprime_Q_P k).dvd_of_dvd_mul_right hdvd
  have := natDegree_le_of_dvd hdvd' hQ0
  rw [natDegree_Q] at this
  omega

/-- `H_N = 0` when `N` lies strictly between two consecutive convergent degrees. -/
theorem det_Hankel_eq_zero_of_between (k N : ℕ) (h1 : d k < N) (h2 : N < d (k + 1)) :
    (Hankel a N).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  set x : Fin N → F := fun j => (Q k).coeff j with hx
  have hQx : vecPoly x = Q k := by
    ext m
    by_cases hm : m < N
    · exact coeff_vecPoly x ⟨m, hm⟩
    · have hQm : (Q k).coeff m = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_Q]; omega)
      rw [hQm]
      refine (degree_lt_iff_coeff_zero _ _).mp (degree_vecPoly_lt x) m (by omega)
  refine ⟨x, ?_, ?_⟩
  · intro h
    apply Q_ne_zero k
    rw [← hQx, h]
    simp [vecPoly]
  · funext i
    rw [← coeff_vecPoly_mul_α, hQx, Pi.zero_apply]
    have hi := i.isLt
    have e : φ (Q k) * α = (φ (Q k) * α - φ (P k)) + φ (P k) := by ring
    rw [e, HahnSeries.coeff_add, coeff_φ_pos (P k) (by omega), add_zero]
    apply coeff_eq_zero_of_lt_orderTop
    rw [orderTop_convergent, WithTop.coe_lt_coe]
    omega

/-- Every natural number is a convergent degree or lies strictly between two consecutive ones. -/
lemma exists_d_le_lt (N : ℕ) : ∃ k, d k ≤ N ∧ N < d (k + 1) := by
  have hex : ∃ k, N < d (k + 1) :=
    ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) (d_strictMono.id_le (N + 1))⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, d_zero]; exact Nat.zero_le _
  · have := Nat.find_min hex (Nat.sub_lt h Nat.one_pos)
    rw [Nat.sub_add_cancel h] at this
    exact not_lt.mp this

/-- **The characterization of the nonvanishing Hankel determinants** (Lemmas 4 and 6):
`det (a_{i+j})_{i,j<N} ≠ 0` iff `N` is one of the convergent degrees `d_0, d_1, d_2, ...`. -/
theorem det_Hankel_ne_zero_iff (N : ℕ) : (Hankel a N).det ≠ 0 ↔ N ∈ Set.range d := by
  constructor
  · intro h
    obtain ⟨k, hk1, hk2⟩ := exists_d_le_lt N
    rcases eq_or_lt_of_le hk1 with h' | h'
    · exact ⟨k, h'⟩
    · exact absurd (det_Hankel_eq_zero_of_between k N h' hk2) h
  · rintro ⟨k, rfl⟩
    exact det_Hankel_d_ne_zero k

end NumberWall
