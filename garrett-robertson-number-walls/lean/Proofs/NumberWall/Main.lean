import Proofs.NumberWall.Hankel
import Proofs.NumberWall.Automatic

set_option linter.style.header false

/-!
  Section 5 of PROOF.md: the Theorem.

  `a` is 3-automatic, but the sequence `N ↦ [det (a_{i+j})_{i,j<N} ≠ 0]` is not
  `b`-automatic for any `b ≥ 2`.
-/

namespace NumberWall

open Polynomial Matrix

/-- The indicator of the nonvanishing Hankel determinants (`h_N` of PROOF.md). -/
def hseq (N : ℕ) : Bool := decide ((Hankel a N).det ≠ 0)

lemma hseq_eq_true_iff (N : ℕ) : hseq N = true ↔ N ∈ Set.range d := by
  rw [hseq, decide_eq_true_iff, det_Hankel_ne_zero_iff]

lemma hseq_eq_false_of_between {k N : ℕ} (h1 : d k < N) (h2 : N < d (k + 1)) :
    hseq N = false := by
  rw [hseq, decide_eq_false_iff_not, not_not]
  exact det_Hankel_eq_zero_of_between k N h1 h2

/-- `h_N = 1` infinitely often. -/
lemma hseq_infinitely_often (M : ℕ) : ∃ n, M ≤ n ∧ hseq n = true :=
  ⟨d M, d_strictMono.id_le M, (hseq_eq_true_iff _).mpr ⟨M, rfl⟩⟩

/-- `h` has arbitrarily long runs of zeros. -/
lemma hseq_long_runs (ℓ : ℕ) : ∃ s, ∀ i < ℓ, hseq (s + i) = false := by
  obtain ⟨k, hk⟩ := letter_degree_unbounded ℓ
  refine ⟨d k + 1, fun i hi => hseq_eq_false_of_between (k := k) (by omega) ?_⟩
  rw [d_succ]
  omega

/-- **The second half of the Theorem**: `(h_N)` is not `b`-automatic for any `b ≥ 2`. -/
theorem hseq_not_automatic (b : ℕ) (hb : 2 ≤ b) : ¬ IsAutomatic b hseq := by
  intro haut
  obtain ⟨A, hA, hblocks⟩ := pumping hb haut hseq_infinitely_often hseq_long_runs
  obtain ⟨m, hm, hzero⟩ := hblocks (2 * A)
  have hBm : 2 * A < b ^ m := lt_of_le_of_lt hm (Nat.lt_pow_self (by omega))
  have hBA : b ^ m ≤ A * b ^ m := Nat.le_mul_of_pos_left _ hA
  -- the first convergent degree `≥ A b^m`
  have hex : ∃ k, A * b ^ m ≤ d k := ⟨A * b ^ m, d_strictMono.id_le _⟩
  classical
  have hfind : A * b ^ m ≤ d (Nat.find hex) := Nat.find_spec hex
  have h2 : 2 ≤ Nat.find hex := by
    by_contra hc
    have : d (Nat.find hex) ≤ d 1 := d_strictMono.monotone (by omega)
    rw [d_one] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hdk : d k < A * b ^ m := not_le.mp (Nat.find_min hex (by omega))
  have hdk1 : A * b ^ m ≤ d (k + 1) := hk ▸ hfind
  have hdkpos : 1 ≤ d k := by
    have : d 1 ≤ d k := d_strictMono.monotone (by omega)
    rwa [d_one] at this
  -- `d_{k+1}` is a convergent degree, so it is not in the block of zeros
  have hbig : (A + 1) * b ^ m ≤ d (k + 1) := by
    by_contra hc
    have h0 := hzero (d (k + 1)) hdk1 (not_le.mp hc)
    have h1 := (hseq_eq_true_iff (d (k + 1))).mpr ⟨k + 1, rfl⟩
    rw [h0] at h1
    exact Bool.noConfusion h1
  -- the gap exceeds `b^m`, contradicting Lemma 5 (b)
  have hgap : b ^ m < (letter k).natDegree := by
    have e : (A + 1) * b ^ m = A * b ^ m + b ^ m := by ring
    have := d_succ k
    omega
  have hsq := letter_degree_sq_le k hdkpos
  have h3 : b ^ m * b ^ m < (letter k).natDegree ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul'' hgap hgap
  have h4 : b ^ m * b ^ m < (2 * A) * b ^ m := by
    have e : (2 * A) * b ^ m = 2 * (A * b ^ m) := by ring
    omega
  have h5 : b ^ m < 2 * A := Nat.lt_of_mul_lt_mul_right h4
  omega

/-! ### `a` is 3-automatic -/

/-- The subsequences occurring in the 3-kernel of `a`:
`T ρ s n = V s (n / 2)` if `n ≡ ρ (mod 2)`, and `0` otherwise. -/
def Tseq (ρ s n : ℕ) : F := if n % 2 = ρ then V s (n / 2) else 0

lemma a_eq_Tseq : a = Tseq 0 1 := rfl

lemma Tseq_step (ρ s c n : ℕ) (hρ : ρ < 2) (hs : s < 3) (hc : c < 3) :
    Tseq ρ s (3 * n + c)
      = κ ((3 * ((ρ + c) % 2) + c) / 2) s
        * Tseq ((ρ + c) % 2) ((3 * ((ρ + c) % 2) + c) / 2) n := by
  unfold Tseq
  have hiff : (3 * n + c) % 2 = ρ ↔ n % 2 = (ρ + c) % 2 := by omega
  by_cases h : n % 2 = (ρ + c) % 2
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    have e : (3 * n + c) / 2 = 3 * (n / 2) + (3 * ((ρ + c) % 2) + c) / 2 := by omega
    rw [e, V_rec _ _ _ (by omega) hs]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]

/-- The 3-kernel of `a` is finite (it has at most `3 · 2 · 3 = 18` elements). -/
theorem finite_kernel_a : (kernel 3 a).Finite := by
  let Fam : F × Fin 2 × Fin 3 → (ℕ → F) := fun x n => x.1 * Tseq x.2.1.val x.2.2.val n
  have key : ∀ e r : ℕ, r < 3 ^ e → (fun n => a (3 ^ e * n + r)) ∈ Set.range Fam := by
    intro e
    induction e with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by simpa using hr
      refine ⟨(1, 0, 1), ?_⟩
      funext n
      simp [Fam, hr0, a_eq_Tseq]
    | succ e ih =>
      intro r hr
      have hpos : 0 < 3 ^ e := pow_pos (by norm_num) e
      have hc : r / 3 ^ e < 3 := by
        rw [Nat.div_lt_iff_lt_mul hpos, mul_comm, ← pow_succ]
        exact hr
      obtain ⟨⟨c₀, ρ, s⟩, hx⟩ := ih (r % 3 ^ e) (Nat.mod_lt _ hpos)
      set c := r / 3 ^ e with hcdef
      set ρ' := (ρ.val + c) % 2 with hρ'
      set s' := (3 * ρ' + c) / 2 with hs'
      have hρ2 : ρ' < 2 := Nat.mod_lt _ (by norm_num)
      have hs3 : s' < 3 := by omega
      refine ⟨(c₀ * κ s' s.val, ⟨ρ', hρ2⟩, ⟨s', hs3⟩), ?_⟩
      funext n
      have e1 : 3 ^ (e + 1) * n + r = 3 ^ e * (3 * n + c) + r % 3 ^ e := by
        have := Nat.div_add_mod r (3 ^ e)
        rw [← hcdef] at this
        rw [pow_succ]
        linear_combination -this
      have e2 := congrFun hx (3 * n + c)
      simp only [Fam] at e2 ⊢
      rw [e1, ← e2, Tseq_step ρ.val s.val c n ρ.isLt s.isLt hc, ← hρ', ← hs', mul_assoc]
  refine (Set.finite_range Fam).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  exact key e r hr

/-- **The first half of the Theorem**: `a` is 3-automatic. -/
theorem a_automatic : IsAutomatic 3 a :=
  isAutomatic_of_finite_kernel (by norm_num) finite_kernel_a

/-! ### The Theorem -/

/-- **Theorem.**  The sequence `a` (with `a (2m) = (-1)^m C(4m+1, m)` mod 3 and
`a (2m+1) = 0`) is 3-automatic, but the sequence recording which of its Hankel determinants
`det (a_{i+j})_{0 ≤ i,j < N}` are nonzero in `F_3` is not `b`-automatic for any `b ≥ 2`. -/
theorem main_theorem :
    IsAutomatic 3 a ∧
      ∀ b : ℕ, 2 ≤ b → ¬ IsAutomatic b (fun N => decide ((Hankel a N).det ≠ 0)) :=
  ⟨a_automatic, hseq_not_automatic⟩

/-- The same theorem with every auxiliary definition of this development unfolded, so that the
statement can be audited using Mathlib notions only.  (`a` is pinned down by the two
hypotheses; `NumberWall.a` satisfies them by `a_even` and `a_odd`.) -/
theorem main_theorem_unfolded
    (s : ℕ → ZMod 3)
    (hs_even : ∀ m : ℕ, s (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3))
    (hs_odd : ∀ m : ℕ, s (2 * m + 1) = 0) :
    (∃ (σ : Type) (_ : Finite σ) (δ : σ → ℕ → σ) (s₀ : σ) (τ : σ → ZMod 3),
        ∀ n : ℕ, s n = τ ((Nat.digits 3 n).reverse.foldl δ s₀))
    ∧ ∀ b : ℕ, 2 ≤ b →
        ¬ ∃ (σ : Type) (_ : Finite σ) (δ : σ → ℕ → σ) (s₀ : σ) (τ : σ → Bool),
          ∀ N : ℕ,
            decide ((Matrix.of fun i j : Fin N => s (i.val + j.val)).det ≠ 0)
              = τ ((Nat.digits b N).reverse.foldl δ s₀) := by
  have hs : s = a := by
    funext n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [hs_even, a_even]
    · rw [hs_odd, a_odd]
  subst hs
  exact main_theorem

/-- The conclusion in terms of kernels: for no `b ≥ 2` is the `b`-kernel of `h` finite. -/
theorem hseq_kernel_infinite (b : ℕ) (hb : 2 ≤ b) : (kernel b hseq).Infinite :=
  fun hfin => hseq_not_automatic b hb (isAutomatic_of_finite_kernel hb hfin)

/-! ### A consequence for integer Hankel determinants (the modular part of Corollary B) -/

lemma IsAutomatic.comp {β γ : Type*} {b : ℕ} {h : ℕ → β} (hh : IsAutomatic b h) (g : β → γ) :
    IsAutomatic b (fun n => g (h n)) := by
  obtain ⟨σ, hσ, δ, s₀, τ, hτ⟩ := hh
  exact ⟨σ, hσ, δ, s₀, fun x => g (τ x), fun n => congrArg g (hτ n)⟩

/-- `Δ_N`: the integer Hankel determinant of `a`, viewed as a `{0,1,2}`-valued sequence. -/
def Delta (N : ℕ) : ℤ := (Matrix.of fun i j : Fin N => ((a (i.val + j.val)).val : ℤ)).det

lemma Delta_cast (N : ℕ) : ((Delta N : ℤ) : ZMod 3) = (Hankel a N).det := by
  rw [Delta, Int.cast_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Hankel, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- For every `k` divisible by 3 (including `k = 0`, i.e. `Δ` itself) and every base
`b ≥ 2`, the sequence `Δ_N mod k` is not `b`-automatic. -/
theorem Delta_mod_not_automatic (k b : ℕ) (hk : 3 ∣ k) (hb : 2 ≤ b) :
    ¬ IsAutomatic b (fun N => (Delta N : ZMod k)) := by
  intro haut
  apply hseq_not_automatic b hb
  have := haut.comp (fun x : ZMod k => decide (ZMod.castHom hk (ZMod 3) x ≠ 0))
  have e : (fun N => decide (ZMod.castHom hk (ZMod 3) (Delta N : ZMod k) ≠ 0)) = hseq := by
    funext N
    rw [hseq, map_intCast, Delta_cast]
  rwa [e] at this

end NumberWall
