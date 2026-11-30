import Proofs.NumberWall.Main

set_option linter.style.header false

/-!
  Corollary A of PROOF.md: the number wall of `a` is not two-dimensional automatic.

  Reference: S. Garrett and S. Robertson, arXiv:2405.14454v2.
  * Definition 2.2: the number wall, `W_{m,n} = det (s_{n+i-j})_{0 ≤ i,j ≤ m}` (up to
    transposition).  Here it is called `wall s m n` (the name `W` is already used in
    `Words.lean` for the prefixes of the limit word).
  * Definitions 3.8 and 3.9: "automatic" means `W = P(x)`, where
    `P(x)_{m,n} = x_{m+n, ⌊(n-m)/2⌋}` and `x` is the image under a `[k',l']`-coding of a
    fixed point of a uniform two-dimensional `[k,l]`-morphism.

  Only the entries with `0 ≤ m ≤ n` are ever constrained below, which is the weakest
  requirement, so the non-existence statements are the strongest ones.
  The "tile" description of Figure 5 of that paper is not formalised.
-/

namespace NumberWall

open Matrix

/-- The number wall (Definition 2.2, up to transposition):
`wall s m n = det (s (n + i - j))_{0 ≤ i,j ≤ m}`.  It is only used for `m ≤ n`, where the
natural-number subtraction is exact. -/
def wall (s : ℕ → ZMod 3) (m n : ℕ) : ZMod 3 :=
  (Matrix.of fun i j : Fin (m + 1) => s (n + i.val - j.val)).det

/-- Row `0` of the wall is the sequence itself. -/
lemma wall_row_zero (s : ℕ → ZMod 3) (n : ℕ) : wall s 0 n = s n := by
  simp [wall]

/-! ### (1) The edge of the wall consists of the Hankel determinants -/

/-- `wall s m m = sign(reversal of the columns) * H_{m+1}`. -/
theorem wall_diag (s : ℕ → ZMod 3) (m : ℕ) :
    wall s m m
      = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℤ) : ZMod 3)
        * (Hankel s (m + 1)).det := by
  rw [wall, ← Matrix.det_permute']
  congr 1
  ext i j
  have hj := j.isLt
  simp only [of_apply, submatrix_apply, id_eq, Hankel, Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

/-- `W_{m,m} = ± H_{m+1}`. -/
theorem wall_diag_eq_or_neg (s : ℕ → ZMod 3) (m : ℕ) :
    wall s m m = (Hankel s (m + 1)).det ∨ wall s m m = -(Hankel s (m + 1)).det := by
  rw [wall_diag]
  rcases Int.units_eq_one_or
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

theorem wall_diag_eq_zero_iff (s : ℕ → ZMod 3) (m : ℕ) :
    wall s m m = 0 ↔ (Hankel s (m + 1)).det = 0 := by
  rcases wall_diag_eq_or_neg s m with h | h
  · rw [h]
  · rw [h, neg_eq_zero]

/-! ### Closure properties of automatic sequences -/

/-- Automatic sequences are closed under `m ↦ u ⌊(A m + B) / c⌋`, paired with the periodic
sequence `m ↦ (A m + B) % c`. -/
theorem isAutomatic_affine_div {β γ : Type*} {b : ℕ} (hb : 2 ≤ b) {t : ℕ → β}
    (ht : IsAutomatic b t) (A B c : ℕ) (hc : 0 < c) (G : β → ℕ → γ) :
    IsAutomatic b (fun m => G (t ((A * m + B) / c)) ((A * m + B) % c)) := by
  apply isAutomatic_of_finite_kernel hb
  have hK : (kernel b t).Finite := finite_kernel_of_isAutomatic hb ht
  have : Finite (kernel b t) := hK.to_subtype
  let Φ : Fin (A + B + 1) × (Fin c → kernel b t) × (Fin c → Fin c) → (ℕ → γ) :=
    fun x m =>
      G ((x.2.1 ⟨(A * m + x.1.val) % c, Nat.mod_lt _ hc⟩).1 ((A * m + x.1.val) / c))
        (x.2.2 ⟨(A * m + x.1.val) % c, Nat.mod_lt _ hc⟩).val
  refine (Set.finite_range Φ).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = b ^ e := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ pow_pos (by omega) e
  rw [← hE] at hr
  set q := (A * r + B) / E with hq
  set ρ := (A * r + B) % E with hρ
  have hsplit : E * q + ρ = A * r + B := Nat.div_add_mod _ _
  have hρlt : ρ < E := Nat.mod_lt _ hEpos
  have hqlt : q < A + B + 1 := by
    rw [hq, Nat.div_lt_iff_lt_mul hEpos]
    have h1 : A * r ≤ A * E := Nat.mul_le_mul_left _ hr.le
    have h2 : B ≤ B * E := Nat.le_mul_of_pos_right _ hEpos
    have h3 : (A + B + 1) * E = A * E + B * E + E := by ring
    omega
  have hsmall : ∀ v : Fin c, (E * v.val + ρ) / c < E := by
    intro v
    rw [Nat.div_lt_iff_lt_mul hc]
    have h1 : E * (v.val + 1) ≤ E * c := Nat.mul_le_mul_left _ v.isLt
    have h2 : E * (v.val + 1) = E * v.val + E := by ring
    omega
  have hmem : ∀ v : Fin c, (fun n => t (E * n + (E * v.val + ρ) / c)) ∈ kernel b t :=
    fun v => ⟨e, _, hE ▸ hsmall v, by rw [hE]⟩
  refine ⟨(⟨q, hqlt⟩, fun v => ⟨_, hmem v⟩,
    fun v => ⟨(E * v.val + ρ) % c, Nat.mod_lt _ hc⟩), ?_⟩
  funext m
  -- the key division identity
  have key : A * (E * m + r) + B
      = c * (E * ((A * m + q) / c)) + (E * ((A * m + q) % c) + ρ) := by
    have h1 := Nat.div_add_mod (A * m + q) c
    calc A * (E * m + r) + B = E * (A * m) + (A * r + B) := by ring
      _ = E * (A * m + q) + ρ := by rw [← hsplit]; ring
      _ = E * (c * ((A * m + q) / c) + (A * m + q) % c) + ρ := by rw [h1]
      _ = _ := by ring
  have hdiv : (A * (E * m + r) + B) / c
      = E * ((A * m + q) / c) + (E * ((A * m + q) % c) + ρ) / c := by
    rw [key, Nat.mul_add_div hc]
  have hmod : (A * (E * m + r) + B) % c = (E * ((A * m + q) % c) + ρ) % c := by
    rw [key, Nat.mul_add_mod]
  simp only [Φ, ← hE]
  rw [hdiv, hmod]

/-- If the shifted sequence `m ↦ h (m+1)` is automatic then so is `h`. -/
theorem isAutomatic_of_succ {β : Type*} {b : ℕ} (hb : 2 ≤ b) {h : ℕ → β}
    (hs : IsAutomatic b (fun m => h (m + 1))) : IsAutomatic b h := by
  apply isAutomatic_of_finite_kernel hb
  have hK := finite_kernel_of_isAutomatic hb hs
  refine (hK.union (hK.image fun g N => if N = 0 then h 0 else g (N - 1))).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = b ^ e := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ pow_pos (by omega) e
  rw [← hE] at hr ⊢
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · right
    refine ⟨fun n => h (E * n + (E - 1) + 1), ⟨e, E - 1, by omega, by rw [← hE]⟩, ?_⟩
    funext N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · simp only [ite_eq_right hN.ne', add_zero]
      congr 1
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_add, mul_one]
      omega
  · left
    refine ⟨e, r - 1, by omega, ?_⟩
    funext N
    simp only [← hE]
    congr 1
    omega

/-- A fixed point of a uniform `k`-morphism (`k ≥ 2`) is `k`-automatic. -/
theorem isAutomatic_of_fixedPoint {B : Type*} [Finite B] {k : ℕ} (hk : 2 ≤ k) (t : ℕ → B)
    (ψ : B → Fin k → B) (ht : ∀ (i : ℕ) (r : Fin k), t (k * i + r.val) = ψ (t i) r) :
    IsAutomatic k t := by
  refine isAutomatic_of_automaton
    (fun s c => if hc : c < k then ψ s ⟨c, hc⟩ else s) (t 0) id (fun n => ?_)
  simp only [id]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hr : n % k < k := Nat.mod_lt _ (by omega)
    have hlt : n / k < n := Nat.div_lt_self hn (by omega)
    have hdig : Nat.digits k n = n % k :: Nat.digits k (n / k) :=
      Nat.digits_def' (by omega) hn
    rw [hdig, List.reverse_cons, List.foldl_append, ← ih _ hlt]
    simp only [List.foldl_cons, List.foldl_nil, dite_eq_left hr]
    rw [← ht (n / k) ⟨n % k, hr⟩]
    simp only [Nat.div_add_mod]

/-- Cobham's description: for `b ≥ 2`, `b`-automatic is the same as being the image under a
coding of a fixed point of a uniform `b`-morphism. -/
theorem isAutomatic_iff_coding_of_fixedPoint {β : Type*} {b : ℕ} (hb : 2 ≤ b) (h : ℕ → β) :
    IsAutomatic b h ↔
      ∃ (B : Type) (_ : Finite B) (ψ : B → Fin b → B) (U : ℕ → B) (c : B → β),
        (∀ (i : ℕ) (r : Fin b), U (b * i + r.val) = ψ (U i) r) ∧ ∀ n, h n = c (U n) := by
  constructor
  · rintro ⟨σ, hσ, δ, s₀, τ, hτ⟩
    -- add a fresh initial state, so that leading zeros are ignored
    let U : ℕ → Option σ := fun n =>
      if n = 0 then none else some ((Nat.digits b n).reverse.foldl δ s₀)
    let ψ : Option σ → Fin b → Option σ := fun x r =>
      match x with
      | none => if r.val = 0 then none else some (δ s₀ r.val)
      | some s => some (δ s r.val)
    refine ⟨Option σ, inferInstance, ψ, U, fun x => x.elim (τ s₀) τ, ?_, ?_⟩
    · intro i r
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · by_cases hr : r.val = 0
        · simp [U, ψ, hr]
        · simp [U, ψ, hr]
      · have hne : b * i + r.val ≠ 0 := by
          have : 0 < b * i := Nat.mul_pos (by omega) hi
          omega
        have hd : Nat.digits b (b * i + r.val) = r.val :: Nat.digits b i := by
          rw [add_comm]
          exact Nat.digits_add b (by omega) r.val i r.isLt (Or.inr hi.ne')
        simp only [U, ψ, ite_eq_right hne, ite_eq_right hi.ne', hd, List.reverse_cons,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [U, hτ 0]
      · simp only [U, ite_eq_right hn.ne', Option.elim_some]
        exact hτ n
  · rintro ⟨B, _, ψ, U, c, hU, hc⟩
    have := (isAutomatic_of_fixedPoint hb U ψ hU).comp c
    have e : h = fun n => c (U n) := funext hc
    rw [e]
    exact this

/-! ### The edge of the wall of `a` is not automatic -/

/-- **The heart of Corollary A**: the sequence `m ↦ W_{m,m}` of the wall of `a` is not
`b`-automatic for any `b ≥ 2`. -/
theorem wall_diag_not_automatic (b : ℕ) (hb : 2 ≤ b) :
    ¬ IsAutomatic b (fun m => wall a m m) := by
  intro haut
  apply hseq_not_automatic b hb
  apply isAutomatic_of_succ hb
  have h := haut.comp (fun v : ZMod 3 => decide (v ≠ 0))
  have e : (fun m => decide (wall a m m ≠ 0)) = fun m => hseq (m + 1) := by
    funext m
    rw [hseq]
    exact decide_eq_decide.mpr (not_congr (wall_diag_eq_zero_iff a m))
  rwa [e] at h

/-- In an array of the paper's form, every sequence `m ↦ x_{2m+β, 0}` is `k`-automatic
(only `k ≥ 2` and `0 < l` are needed). -/
theorem isAutomatic_coded_column {k l k' l' : ℕ} (hk : 2 ≤ k) (hl : 0 < l) (hk' : 0 < k')
    (hl' : 0 < l') {A : Type*} [Finite A] (φm : A → Fin k → Fin l → A) (T : ℕ → ℕ → A)
    (code : A → Fin k' → Fin l' → ZMod 3)
    (hT : ∀ (i j : ℕ) (r : Fin k) (c : Fin l), T (k * i + r.val) (l * j + c.val) = φm (T i j) r c)
    (β : ℕ) :
    IsAutomatic k (fun m =>
      code (T ((2 * m + β) / k') 0) ⟨(2 * m + β) % k', Nat.mod_lt _ hk'⟩ ⟨0, hl'⟩) := by
  -- the first column of `T` is a fixed point of a uniform `k`-morphism
  have hcol : IsAutomatic k (fun i => T i 0) := by
    refine isAutomatic_of_fixedPoint hk (fun i => T i 0) (fun x r => φm x r ⟨0, hl⟩) ?_
    intro i r
    simpa using hT i 0 r ⟨0, hl⟩
  have h := isAutomatic_affine_div hk hcol 2 β k' hk'
    (fun y r => if hr : r < k' then code y ⟨r, hr⟩ ⟨0, hl'⟩ else 0)
  simpa only [Nat.mod_lt _ hk', dite_eq_left] using h

/-! ### The final statements

They only use Mathlib notions and `wall`.  The sequence is pinned down by the hypotheses
`ha_even`, `ha_odd` (satisfied by `NumberWall.a`, see `a_even`, `a_odd`). -/

lemma eq_a_of_even_odd (s : ℕ → ZMod 3)
    (hs_even : ∀ m : ℕ, s (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3))
    (hs_odd : ∀ m : ℕ, s (2 * m + 1) = 0) : s = a := by
  funext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [hs_even, a_even]
  · rw [hs_odd, a_odd]

/-- **(2)** The number wall of `a` is not automatic in the sense of Definitions 3.8 and 3.9
of Garrett–Robertson: there are no `[k,l]`-morphism, fixed point and `[k',l']`-coding with
`W_{m,n} = x_{m+n, ⌊(n-m)/2⌋}` for all `m ≤ n`. -/
theorem wall_not_automatic_GR
    (a : ℕ → ZMod 3)
    (ha_even : ∀ m : ℕ, a (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3))
    (ha_odd : ∀ m : ℕ, a (2 * m + 1) = 0) :
    ¬ ∃ (k l k' l' : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ l) (hk' : 1 ≤ k') (hl' : 1 ≤ l')
        (A : Type) (_ : Finite A) (φ : A → Fin k → Fin l → A) (T : ℕ → ℕ → A)
        (code : A → Fin k' → Fin l' → ZMod 3),
      (∀ (i j : ℕ) (r : Fin k) (c : Fin l), T (k * i + r.val) (l * j + c.val) = φ (T i j) r c) ∧
      (∀ m n : ℕ, m ≤ n →
        wall a m n =
          code (T ((m + n) / k') ((n - m) / 2 / l'))
            ⟨(m + n) % k', Nat.mod_lt _ hk'⟩ ⟨(n - m) / 2 % l', Nat.mod_lt _ hl'⟩) := by
  obtain rfl := eq_a_of_even_odd a ha_even ha_odd
  rintro ⟨k, l, k', l', hk, hl, hk', hl', A, _, φm, T, code, hT, hW⟩
  apply wall_diag_not_automatic k hk
  have h := isAutomatic_coded_column hk (by omega) hk' hl' φm T code hT 0
  have e : (fun m => wall NumberWall.a m m) = fun m =>
      code (T ((2 * m + 0) / k') 0) ⟨(2 * m + 0) % k', Nat.mod_lt _ hk'⟩ ⟨0, hl'⟩ := by
    funext m
    rw [hW m m le_rfl]
    have e1 : m + m = 2 * m + 0 := by omega
    simp only [e1, Nat.sub_self, Nat.zero_div, Nat.zero_mod]
  rw [e]
  exact h

/-- **(3)** The number wall of `a` is not a two-dimensional `k`-automatic array
(Allouche–Shallit) for any `k ≥ 2`: no finite automaton, reading the pairs of base-`k`
digits of `(m, n)` padded to equal length, most significant first, computes `W_{m,n}`
on all `m ≤ n`. -/
theorem wall_not_automatic_2d
    (a : ℕ → ZMod 3)
    (ha_even : ∀ m : ℕ, a (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3))
    (ha_odd : ∀ m : ℕ, a (2 * m + 1) = 0) :
    ¬ ∃ (k : ℕ) (_ : 2 ≤ k) (σ : Type) (_ : Finite σ) (δ : σ → ℕ × ℕ → σ) (s₀ : σ)
        (τ : σ → ZMod 3),
      ∀ m n : ℕ, m ≤ n →
        wall a m n = τ (List.foldl δ s₀
          (List.zip
            ((Nat.digits k m).reverse.leftpad
              (max (Nat.digits k m).length (Nat.digits k n).length) 0)
            ((Nat.digits k n).reverse.leftpad
              (max (Nat.digits k m).length (Nat.digits k n).length) 0))) := by
  obtain rfl := eq_a_of_even_odd a ha_even ha_odd
  rintro ⟨k, hk, σ, hσ, δ, s₀, τ, h⟩
  apply wall_diag_not_automatic k hk
  refine ⟨σ, hσ, fun s c => δ s (c, c), s₀, τ, fun m => ?_⟩
  change wall NumberWall.a m m = _
  rw [h m m le_rfl]
  -- on the diagonal there is no padding
  have hpad : (Nat.digits k m).reverse.leftpad
      (max (Nat.digits k m).length (Nat.digits k m).length) 0 = (Nat.digits k m).reverse := by
    simp [List.leftpad]
  have hzip : ∀ w : List ℕ, w.zip w = w.map (fun c => (c, c)) := by
    intro w
    induction w with
    | nil => rfl
    | cons c w ih => simp [ih]
  rw [hpad, hzip, List.foldl_map]

/-- With the series indexed from `1`, as in the paper (`s_i = a_{i-1}` for `i ≥ 1`, `s_0`
arbitrary), the diagonal `n = m + 1` of the wall of `s` is the diagonal of the wall of `a`. -/
lemma wall_shift (a s : ℕ → ZMod 3) (hs : ∀ i : ℕ, s (i + 1) = a i) (m n : ℕ) (hmn : m ≤ n) :
    wall s m (n + 1) = wall a m n := by
  unfold wall
  congr 1
  ext i j
  have hj := j.isLt
  simp only [of_apply]
  rw [← hs]
  congr 1
  omega

/-- **(4)** The same as (2) for the series indexed from `1`, requiring agreement only on
`m + 1 ≤ n` (no shift of the column index). -/
theorem wall_not_automatic_GR_indexed_from_one
    (a : ℕ → ZMod 3)
    (ha_even : ∀ m : ℕ, a (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3))
    (ha_odd : ∀ m : ℕ, a (2 * m + 1) = 0)
    (s : ℕ → ZMod 3) (hs : ∀ i : ℕ, s (i + 1) = a i) :
    ¬ ∃ (k l k' l' : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ l) (hk' : 1 ≤ k') (hl' : 1 ≤ l')
        (A : Type) (_ : Finite A) (φ : A → Fin k → Fin l → A) (T : ℕ → ℕ → A)
        (code : A → Fin k' → Fin l' → ZMod 3),
      (∀ (i j : ℕ) (r : Fin k) (c : Fin l), T (k * i + r.val) (l * j + c.val) = φ (T i j) r c) ∧
      (∀ m n : ℕ, m + 1 ≤ n →
        wall s m n =
          code (T ((m + n) / k') ((n - m) / 2 / l'))
            ⟨(m + n) % k', Nat.mod_lt _ hk'⟩ ⟨(n - m) / 2 % l', Nat.mod_lt _ hl'⟩) := by
  obtain rfl := eq_a_of_even_odd a ha_even ha_odd
  rintro ⟨k, l, k', l', hk, hl, hk', hl', A, _, φm, T, code, hT, hW⟩
  apply wall_diag_not_automatic k hk
  have h := isAutomatic_coded_column hk (by omega) hk' hl' φm T code hT 1
  have e : (fun m => wall NumberWall.a m m) = fun m =>
      code (T ((2 * m + 1) / k') 0) ⟨(2 * m + 1) % k', Nat.mod_lt _ hk'⟩ ⟨0, hl'⟩ := by
    funext m
    rw [← wall_shift NumberWall.a s hs m m le_rfl, hW m (m + 1) le_rfl]
    have e1 : m + (m + 1) = 2 * m + 1 := by omega
    have e2 : (m + 1 - m) / 2 = 0 := by omega
    simp only [e1, e2, Nat.zero_div, Nat.zero_mod]
  rw [e]
  exact h

/-- The hypothesis of Conjecture 5.1 holds in the paper's own sense (Theorem 3.2, with a
`1`-coding): `a` is the image under a coding of a fixed point of a uniform `3`-morphism. -/
theorem a_coding_of_fixedPoint
    (a : ℕ → ZMod 3)
    (ha_even : ∀ m : ℕ, a (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3))
    (ha_odd : ∀ m : ℕ, a (2 * m + 1) = 0) :
    ∃ (B : Type) (_ : Finite B) (ψ : B → Fin 3 → B) (U : ℕ → B) (c : B → ZMod 3),
      (∀ (i : ℕ) (r : Fin 3), U (3 * i + r.val) = ψ (U i) r) ∧ ∀ n, a n = c (U n) := by
  obtain rfl := eq_a_of_even_odd a ha_even ha_odd
  exact (isAutomatic_iff_coding_of_fixedPoint (by norm_num) _).mp a_automatic

/-- Likewise for the sequence indexed from `1`: `s` is `3`-automatic whatever `s 0` is. -/
theorem shifted_coding_of_fixedPoint
    (a : ℕ → ZMod 3)
    (ha_even : ∀ m : ℕ, a (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3))
    (ha_odd : ∀ m : ℕ, a (2 * m + 1) = 0)
    (s : ℕ → ZMod 3) (hs : ∀ i : ℕ, s (i + 1) = a i) :
    ∃ (B : Type) (_ : Finite B) (ψ : B → Fin 3 → B) (U : ℕ → B) (c : B → ZMod 3),
      (∀ (i : ℕ) (r : Fin 3), U (3 * i + r.val) = ψ (U i) r) ∧ ∀ n, s n = c (U n) := by
  obtain rfl := eq_a_of_even_odd a ha_even ha_odd
  refine (isAutomatic_iff_coding_of_fixedPoint (by norm_num) _).mp ?_
  apply isAutomatic_of_succ (by norm_num)
  have e : (fun m => s (m + 1)) = NumberWall.a := funext hs
  rw [e]
  exact a_automatic

end NumberWall
