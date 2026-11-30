import Mathlib

set_option linter.style.header false

/-!
  Automatic sequences: the definition used in the theorem, its equivalence with the
  finiteness of the `b`-kernel, and the pumping lemma (Lemma 7 of PROOF.md).

  This file is independent of the rest of the development.
-/

namespace NumberWall

/-- A sequence `h : ℕ → β` is **`b`-automatic** if there is a deterministic finite automaton
with output that computes `h n` from the base-`b` expansion of `n`, read most significant
digit first.

`Nat.digits b n` is the list of base-`b` digits of `n`, least significant first and without
leading zeros (so it is empty for `n = 0`); hence we feed its reverse to the automaton.
Only the behaviour on these canonical expansions is constrained (nothing is required about
leading zeros), which is the weakest form of the definition; so a statement
`¬ IsAutomatic b h` is the strongest one.  The transition function takes any natural number
as an input letter, but only the letters `< b` are ever used. -/
def IsAutomatic {β : Type*} (b : ℕ) (h : ℕ → β) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (δ : σ → ℕ → σ) (s₀ : σ) (τ : σ → β),
    ∀ n : ℕ, h n = τ ((Nat.digits b n).reverse.foldl δ s₀)

/-- The **`b`-kernel** of `h`: all subsequences `n ↦ h (b^e n + r)` with `r < b^e`. -/
def kernel {β : Type*} (b : ℕ) (h : ℕ → β) : Set (ℕ → β) :=
  {g | ∃ e r : ℕ, r < b ^ e ∧ g = fun n => h (b ^ e * n + r)}

lemma self_mem_kernel {β : Type*} (b : ℕ) (h : ℕ → β) : h ∈ kernel b h :=
  ⟨0, 0, by simp, by funext n; simp⟩

/-- The kernel is closed under `g ↦ (n ↦ g (b n + c))` for digits `c < b`. -/
lemma kernel_step {β : Type*} {b : ℕ} {h g : ℕ → β} (hg : g ∈ kernel b h) {c : ℕ}
    (hc : c < b) : (fun n => g (b * n + c)) ∈ kernel b h := by
  obtain ⟨e, r, hr, rfl⟩ := hg
  refine ⟨e + 1, b ^ e * c + r, ?_, ?_⟩
  · calc b ^ e * c + r < b ^ e * c + b ^ e := by omega
      _ = b ^ e * (c + 1) := by ring
      _ ≤ b ^ e * b := Nat.mul_le_mul_left _ hc
      _ = b ^ (e + 1) := by rw [pow_succ]
  · funext n
    change h (b ^ e * (b * n + c) + r) = h (b ^ (e + 1) * n + (b ^ e * c + r))
    congr 1
    rw [pow_succ]; ring

/-- An automaton whose state set is any finite type (in any universe) will do. -/
lemma isAutomatic_of_automaton {β : Type*} {σ : Type*} [Finite σ] {b : ℕ} {h : ℕ → β}
    (δ : σ → ℕ → σ) (s₀ : σ) (τ : σ → β)
    (hτ : ∀ n : ℕ, h n = τ ((Nat.digits b n).reverse.foldl δ s₀)) : IsAutomatic b h := by
  obtain ⟨k, ⟨E⟩⟩ := Finite.exists_equiv_fin σ
  refine ⟨Fin k, inferInstance, fun s c => E (δ (E.symm s) c), E s₀, fun s => τ (E.symm s),
    fun n => ?_⟩
  have key : ∀ (l : List ℕ) (s : σ),
      l.foldl (fun s c => E (δ (E.symm s) c)) (E s) = E (l.foldl δ s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons c l ih =>
      intro s
      rw [List.foldl_cons, List.foldl_cons, E.symm_apply_apply, ih]
  rw [key]
  change h n = τ (E.symm (E _))
  rw [E.symm_apply_apply]
  exact hτ n

/-- A finite `b`-kernel implies automaticity. -/
theorem isAutomatic_of_finite_kernel {β : Type*} {b : ℕ} (hb : 2 ≤ b) {h : ℕ → β}
    (hfin : (kernel b h).Finite) : IsAutomatic b h := by
  classical
  have : Finite (kernel b h) := hfin.to_subtype
  -- first an automaton reading the least significant digit first, with state set the kernel
  let step : kernel b h → ℕ → kernel b h := fun g c =>
    if hc : c < b then ⟨fun n => g.1 (b * n + c), kernel_step g.2 hc⟩ else g
  have hstep : ∀ (l : List ℕ) (g : kernel b h), (∀ c ∈ l, c < b) →
      (l.foldl step g).1 0 = g.1 (Nat.ofDigits b l) := by
    intro l
    induction l with
    | nil => intro g _; simp [Nat.ofDigits]
    | cons c l ih =>
      intro g hl
      have hc : c < b := hl c List.mem_cons_self
      rw [List.foldl_cons, ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      simp only [step, dite_eq_left hc, Nat.ofDigits_cons]
      rw [add_comm]
  -- then reverse it: the state after reading a prefix is the transformation it induces
  let Φ : (kernel b h → kernel b h) → ℕ → (kernel b h → kernel b h) :=
    fun ψ c s => ψ (step s c)
  have hrev : ∀ (l : List ℕ) (ψ : kernel b h → kernel b h),
      l.reverse.foldl Φ ψ = fun s => ψ (l.foldl step s) := by
    intro l
    induction l with
    | nil => intro ψ; rfl
    | cons c l ih =>
      intro ψ
      rw [List.reverse_cons, List.foldl_append, ih]
      rfl
  refine isAutomatic_of_automaton Φ id
    (fun ψ => (ψ ⟨h, self_mem_kernel b h⟩).1 0) (fun n => ?_)
  rw [hrev]
  simp only [id]
  rw [hstep _ _ (fun c hc => Nat.digits_lt_base hb hc), Nat.ofDigits_digits]

/-- The base-`b` digits of `b^m a + r` with `r < b^m` and `a ≥ 1`. -/
lemma digits_block {b : ℕ} (hb : 2 ≤ b) {a m r : ℕ} (ha : 0 < a) (hr : r < b ^ m) :
    Nat.digits b (b ^ m * a + r)
      = (Nat.digits b r ++ List.replicate (m - (Nat.digits b r).length) 0)
        ++ Nat.digits b a := by
  have hlen : (Nat.digits b r).length ≤ m :=
    (Nat.digits_length_le_iff hb r).mpr hr
  rw [Nat.digits_append_zeroes_append_digits hb ha]
  congr 1
  have : (Nat.digits b r).length + (m - (Nat.digits b r).length) = m := by omega
  rw [this, add_comm]

/-- Conversely an automatic sequence has a finite kernel (this direction is only recorded to
certify that `IsAutomatic` is the usual notion). -/
theorem finite_kernel_of_isAutomatic {β : Type*} {b : ℕ} (hb : 2 ≤ b) {h : ℕ → β}
    (haut : IsAutomatic b h) : (kernel b h).Finite := by
  classical
  obtain ⟨σ, _, δ, s₀, τ, hτ⟩ := haut
  -- a kernel element is determined by its value at `0` and a transformation of the states
  let F : (σ → σ) × Set.range τ → (ℕ → β) := fun x n =>
    if n = 0 then x.2.1 else τ (x.1 ((Nat.digits b n).reverse.foldl δ s₀))
  refine (Set.finite_range F).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  let w : List ℕ := Nat.digits b r ++ List.replicate (e - (Nat.digits b r).length) 0
  have h0 : h r ∈ Set.range τ := ⟨_, (hτ r).symm⟩
  refine ⟨(fun s => w.reverse.foldl δ s, ⟨h r, h0⟩), ?_⟩
  funext n
  simp only [F]
  split_ifs with hn
  · simp [hn]
  · rw [hτ (b ^ e * n + r), digits_block hb (Nat.pos_of_ne_zero hn) hr]
    simp only [w, List.reverse_append, List.foldl_append]

/-- Eilenberg's characterisation: for `b ≥ 2`, `b`-automatic means finite `b`-kernel. -/
theorem isAutomatic_iff_finite_kernel {β : Type*} {b : ℕ} (hb : 2 ≤ b) (h : ℕ → β) :
    IsAutomatic b h ↔ (kernel b h).Finite :=
  ⟨finite_kernel_of_isAutomatic hb, isAutomatic_of_finite_kernel hb⟩

/-- **Lemma 7** (pumping).  If `h : ℕ → Bool` is `b`-automatic, takes the value `true`
infinitely often and has arbitrarily long runs of `false`, then there is `a ≥ 1` such that
`h` vanishes on the whole block `[a b^m, (a+1) b^m)` for infinitely many `m`. -/
theorem pumping {b : ℕ} (hb : 2 ≤ b) {h : ℕ → Bool} (haut : IsAutomatic b h)
    (hones : ∀ M : ℕ, ∃ n, M ≤ n ∧ h n = true)
    (hruns : ∀ ℓ : ℕ, ∃ s, ∀ i < ℓ, h (s + i) = false) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ M : ℕ, ∃ m, M ≤ m ∧
      ∀ n, a * b ^ m ≤ n → n < (a + 1) * b ^ m → h n = false := by
  classical
  obtain ⟨σ, _, δ, s₀, τ, hτ⟩ := haut
  -- for every `m` there is some block `[a_m b^m, (a_m+1) b^m)` of zeros with `a_m ≥ 1`
  have hblock : ∀ m : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ r < b ^ m, h (b ^ m * a + r) = false := by
    intro m
    have hpos : 0 < b ^ m := pow_pos (by omega) m
    obtain ⟨n₁, hn₁, htrue⟩ := hones (b ^ m)
    obtain ⟨s, hs⟩ := hruns (n₁ + 2 * b ^ m + 1)
    have hsn : n₁ < s := by
      by_contra hc
      rw [not_lt] at hc
      have := hs (n₁ - s) (by omega)
      rw [Nat.add_sub_cancel' hc, htrue] at this
      exact Bool.noConfusion this
    refine ⟨s / b ^ m + 1, Nat.le_add_left 1 _, fun r hr => ?_⟩
    have hbounds : s ≤ b ^ m * (s / b ^ m + 1) + r ∧
        b ^ m * (s / b ^ m + 1) + r - s < n₁ + 2 * b ^ m + 1 := by
      have hdm := Nat.div_add_mod s (b ^ m)
      have hmod := Nat.mod_lt s hpos
      rw [mul_add, mul_one]
      generalize b ^ m * (s / b ^ m) = D at hdm ⊢
      generalize s % b ^ m = f at hdm hmod
      generalize b ^ m = B at hmod hr ⊢
      omega
    obtain ⟨h1, h2⟩ := hbounds
    have := hs _ h2
    rwa [Nat.add_sub_cancel' h1] at this
  choose A hA1 hA using hblock
  -- pigeonhole on the state reached after reading `a_m`
  let z : ℕ → σ := fun m => (Nat.digits b (A m)).reverse.foldl δ s₀
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber z
  have hyinf : (z ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  obtain ⟨m₀, hm₀⟩ := hyinf.nonempty
  refine ⟨A m₀, hA1 m₀, fun M => ?_⟩
  obtain ⟨m, hm, hMm⟩ := hyinf.exists_gt M
  refine ⟨m, hMm.le, fun n hn1 hn2 => ?_⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r < b ^ m, n = b ^ m * A m₀ + r := by
    have e1 : A m₀ * b ^ m = b ^ m * A m₀ := mul_comm _ _
    have e2 : (A m₀ + 1) * b ^ m = b ^ m * A m₀ + b ^ m := by ring
    exact ⟨n - b ^ m * A m₀, by omega, by omega⟩
  have hz : z m₀ = z m := by
    have a1 : z m₀ = y := hm₀
    have a2 : z m = y := hm
    rw [a1, a2]
  have hzero := hA m r hr
  rw [hτ] at hzero ⊢
  rw [digits_block hb (hA1 m₀) hr, List.reverse_append, List.foldl_append]
  rw [digits_block hb (hA1 m) hr, List.reverse_append, List.foldl_append] at hzero
  change τ (List.foldl δ (z m₀) _) = false
  rw [hz]
  exact hzero

end NumberWall
