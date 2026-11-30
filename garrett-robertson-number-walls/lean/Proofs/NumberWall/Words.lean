import Proofs.NumberWall.Recursion

set_option linter.style.header false

/-!
  The continued fraction (Section 3 of PROOF.md): the words `Ω n`, Lemma 4
  (`M(Ω n) = N n`), the continuants `Q k`, `P k` of the limit word, the degrees `d k`
  and Lemma 5.
-/

namespace NumberWall

open Polynomial Matrix

/-! ### Continuant matrices -/

/-- The matrix `[[c, 1], [1, 0]]` of one partial quotient. -/
noncomputable def letterMat (c : R) : Matrix (Fin 2) (Fin 2) R := !![c, 1; 1, 0]

/-- `M(c_1, ..., c_k) = ∏ [[c_i, 1], [1, 0]]`. -/
noncomputable def M (l : List R) : Matrix (Fin 2) (Fin 2) R := (l.map letterMat).prod

@[simp] lemma M_nil : M [] = 1 := rfl

lemma M_cons (c : R) (l : List R) : M (c :: l) = letterMat c * M l := by
  simp [M]

lemma M_append (l₁ l₂ : List R) : M (l₁ ++ l₂) = M l₁ * M l₂ := by
  simp [M]

lemma M_singleton (c : R) : M [c] = letterMat c := by simp [M]

lemma det_letterMat (c : R) : (letterMat c).det = -1 := by
  rw [letterMat, det_fin_two_of]; ring

lemma det_M (l : List R) : (M l).det = (-1) ^ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [M_cons, det_mul, det_letterMat, ih, List.length_cons, pow_succ]; ring

lemma M_cons_00 (c : R) (l : List R) : M (c :: l) 0 0 = c * M l 0 0 + M l 1 0 := by
  simp [M_cons, letterMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma M_cons_10 (c : R) (l : List R) : M (c :: l) 1 0 = M l 0 0 := by
  simp [M_cons, letterMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The sum of the degrees of the letters of a word. -/
noncomputable def degSum (l : List R) : ℕ := (l.map natDegree).sum

@[simp] lemma degSum_nil : degSum [] = 0 := rfl
@[simp] lemma degSum_cons (c : R) (l : List R) : degSum (c :: l) = c.natDegree + degSum l := by
  simp [degSum]
@[simp] lemma degSum_append (l₁ l₂ : List R) : degSum (l₁ ++ l₂) = degSum l₁ + degSum l₂ := by
  simp [degSum]

/-- For a word all of whose letters have positive degree, the continuant has degree equal to
the sum of the degrees, and the entry below it has smaller degree. -/
lemma degree_continuant (l : List R) (hl : ∀ c ∈ l, 0 < c.natDegree) :
    (M l 0 0).degree = (degSum l : WithBot ℕ) ∧ (M l 1 0).degree < (degSum l : WithBot ℕ) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc : 0 < c.natDegree := hl c List.mem_cons_self
    have hc0 : c ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hc; exact lt_irrefl _ hc
    obtain ⟨h1, h2⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hlead : (c * M l 0 0).degree = (degSum (c :: l) : WithBot ℕ) := by
      rw [degree_mul, h1, degree_eq_natDegree hc0, degSum_cons]
      norm_cast
    have hlt : (degSum l : WithBot ℕ) < (degSum (c :: l) : WithBot ℕ) := by
      rw [degSum_cons]
      exact_mod_cast Nat.lt_add_of_pos_left hc
    constructor
    · rw [M_cons_00, degree_add_eq_left_of_degree_lt, hlead]
      rw [hlead]; exact h2.trans hlt
    · rw [M_cons_10, h1]; exact hlt

lemma continuant_ne_zero (l : List R) (hl : ∀ c ∈ l, 0 < c.natDegree) : M l 0 0 ≠ 0 := by
  intro h
  have := (degree_continuant l hl).1
  rw [h, degree_zero] at this
  exact WithBot.bot_ne_coe this

lemma natDegree_continuant (l : List R) (hl : ∀ c ∈ l, 0 < c.natDegree) :
    (M l 0 0).natDegree = degSum l :=
  natDegree_eq_of_degree_eq_some (degree_continuant l hl).1

/-! ### The words `Ω n` -/

/-- `Ω_0 = ∅`, `Ω_1 = (T)`, `Ω_{n+2} = Ω_{n+1}, -T, Ω_n^[3], -T, Ω_{n+1}`. -/
noncomputable def Om : ℕ → List R
  | 0 => []
  | 1 => [X]
  | n + 2 => Om (n + 1) ++ (-X) :: ((Om n).map (· ^ 3) ++ (-X) :: Om (n + 1))

@[simp] lemma Om_zero : Om 0 = [] := by rw [Om]
@[simp] lemma Om_one : Om 1 = [X] := by rw [Om]
lemma Om_add_two (n : ℕ) :
    Om (n + 2) = Om (n + 1) ++ (-X) :: ((Om n).map (· ^ 3) ++ (-X) :: Om (n + 1)) := by
  rw [Om]

/-- Induction along the two-step recursion of `Ω`. -/
lemma two_step {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : ∀ n, P n → P (n + 1) → P (n + 2)) :
    ∀ n, P n := by
  intro n
  have : P n ∧ P (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, h2 n ih.1 ih.2⟩
  exact this.1

lemma M_map_cube (l : List R) : M (l.map (· ^ 3)) = cubeHom (M l) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, M_cons, M_cons, map_mul, ih]
    congr 1
    ext1 i j
    rw [cubeHom_apply]
    fin_cases i <;> fin_cases j <;> simp [letterMat]

lemma letterMat_neg_X : letterMat (-X) = Gmat := rfl

/-- **Lemma 4** (matrix part): `M(Ω n) = N n`. -/
theorem M_Om (n : ℕ) : M (Om n) = Nmat n := by
  induction n using two_step with
  | h0 =>
    rw [Om_zero, M_nil, Nmat]
    simp [one_fin_two]
  | h1 =>
    have hq : q 1 = X := by simp [q_succ]
    have hp : p 1 = 1 := by simp [p_succ]
    have hu : u 1 = 0 := by simp [u_succ]
    rw [Om_one, M_singleton, letterMat, Nmat, hq, hp, hu]
  | h2 n ih0 ih1 =>
    rw [Om_add_two, M_append, M_cons, M_append, M_cons, M_map_cube, ih0, ih1, letterMat_neg_X,
      Nmat_rec]
    simp only [Matrix.mul_assoc]

lemma natDegree_neg_X : (-X : R).natDegree = 1 := by rw [natDegree_neg, natDegree_X]

/-- Every letter of `Ω n` has degree `3^j` for some `j` with `2j < n`. -/
lemma natDegree_of_mem_Om (n : ℕ) : ∀ c ∈ Om n, ∃ j, 2 * j < n ∧ c.natDegree = 3 ^ j := by
  induction n using two_step with
  | h0 => simp
  | h1 =>
    intro c hc
    rw [Om_one, List.mem_singleton] at hc
    exact ⟨0, by omega, by rw [hc, natDegree_X, pow_zero]⟩
  | h2 n ih0 ih1 =>
    intro c hc
    rw [Om_add_two] at hc
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hc
    have old : c ∈ Om (n + 1) → ∃ j, 2 * j < n + 2 ∧ c.natDegree = 3 ^ j := by
      intro h
      obtain ⟨j, hj, e⟩ := ih1 c h
      exact ⟨j, by omega, e⟩
    have mid : c = -X → ∃ j, 2 * j < n + 2 ∧ c.natDegree = 3 ^ j := by
      intro h
      exact ⟨0, by omega, by rw [h, natDegree_neg_X, pow_zero]⟩
    rcases hc with h | h | ⟨b, hb, rfl⟩ | h | h
    · exact old h
    · exact mid h
    · obtain ⟨j, hj, e⟩ := ih0 b hb
      refine ⟨j + 1, by omega, ?_⟩
      rw [natDegree_pow, e, pow_succ, mul_comm]
    · exact mid h
    · exact old h

lemma natDegree_pos_of_mem_Om {n : ℕ} {c : R} (h : c ∈ Om n) : 0 < c.natDegree := by
  obtain ⟨j, -, e⟩ := natDegree_of_mem_Om n c h
  rw [e]; positivity

/-- `Ω_{2j+1}` contains a letter of degree `3^j`. -/
lemma exists_big_letter (j : ℕ) : ∃ c ∈ Om (2 * j + 1), c.natDegree = 3 ^ j := by
  induction j with
  | zero => exact ⟨X, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨c ^ 3, ?_, ?_⟩
    · have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
      rw [this, Om_add_two]
      simp only [List.mem_append, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))
    · rw [natDegree_pow, e, pow_succ, mul_comm]

lemma degSum_map_cube (l : List R) : degSum (l.map (· ^ 3)) = 3 * degSum l := by
  induction l with
  | nil => simp
  | cons c l ih => rw [List.map_cons, degSum_cons, degSum_cons, ih, natDegree_pow]; ring

/-- The degrees of the letters of `Ω n` add up to `t_n = (3^n - 1)/2`. -/
lemma degSum_Om (n : ℕ) : degSum (Om n) = t n := by
  induction n using two_step with
  | h0 => simp
  | h1 => simp [t_succ]
  | h2 n ih0 ih1 =>
    rw [Om_add_two]
    simp only [degSum_append, degSum_cons, degSum_map_cube, natDegree_neg_X, ih0, ih1]
    have a := two_t_add_one n
    have b := two_t_add_one (n + 1)
    have c := two_t_add_one (n + 2)
    rw [pow_succ] at b
    rw [pow_succ, pow_succ] at c
    omega

lemma le_length_Om (n : ℕ) : n ≤ (Om n).length := by
  induction n using two_step with
  | h0 => simp
  | h1 => simp
  | h2 n ih0 ih1 =>
    rw [Om_add_two]
    simp only [List.length_append, List.length_cons, List.length_map]
    omega

lemma Om_prefix_succ (n : ℕ) : Om n <+: Om (n + 1) := by
  cases n with
  | zero => rw [Om_zero]; exact List.nil_prefix
  | succ n => rw [Om_add_two]; exact List.prefix_append _ _

lemma Om_prefix {m n : ℕ} (h : m ≤ n) : Om m <+: Om n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (Om_prefix_succ n)

/-! ### The limit word -/

/-- The `(k+1)`-st letter `c_{k+1}` of the limit word `Ω_∞` (so `letter 0 = c_1`). -/
noncomputable def letter (k : ℕ) : R :=
  (Om (k + 1))[k]'(Nat.lt_of_succ_le (le_length_Om (k + 1)))

lemma getElem_Om {n k : ℕ} (h : k < (Om n).length) : (Om n)[k] = letter k := by
  have hk : k < (Om (k + 1)).length := Nat.lt_of_succ_le (le_length_Om (k + 1))
  unfold letter
  rcases le_total n (k + 1) with hn | hn
  · exact (Om_prefix hn).getElem h
  · exact ((Om_prefix hn).getElem hk).symm

/-- The word `(c_1, ..., c_k)`. -/
noncomputable def W (k : ℕ) : List R := (List.range k).map letter

@[simp] lemma length_W (k : ℕ) : (W k).length = k := by simp [W]

lemma W_succ (k : ℕ) : W (k + 1) = W k ++ [letter k] := by
  simp [W, List.range_succ]

lemma take_Om {n k : ℕ} (h : k ≤ (Om n).length) : (Om n).take k = W k := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    rw [List.getElem_take, getElem_Om]
    simp [W]

lemma W_length_Om (n : ℕ) : W (Om n).length = Om n := by
  rw [← take_Om le_rfl, List.take_length]

lemma natDegree_letter (k : ℕ) : ∃ j, (letter k).natDegree = 3 ^ j := by
  have hk : k < (Om (k + 1)).length := Nat.lt_of_succ_le (le_length_Om (k + 1))
  have hm : letter k ∈ Om (k + 1) := by
    rw [← getElem_Om hk]; exact List.getElem_mem hk
  obtain ⟨j, -, e⟩ := natDegree_of_mem_Om _ _ hm
  exact ⟨j, e⟩

lemma natDegree_letter_pos (k : ℕ) : 0 < (letter k).natDegree := by
  obtain ⟨j, e⟩ := natDegree_letter k
  rw [e]; positivity

lemma natDegree_pos_of_mem_W {k : ℕ} {c : R} (h : c ∈ W k) : 0 < c.natDegree := by
  simp only [W, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  exact natDegree_letter_pos i

/-! ### Convergents and their degrees -/

/-- Denominator `Q_k` of the `k`-th convergent `[0; c_1, ..., c_k]`. -/
noncomputable def Q (k : ℕ) : R := M (W k) 0 0

/-- Numerator `P_k` of the `k`-th convergent. -/
noncomputable def P (k : ℕ) : R := M (W k) 1 0

/-- `d_k = deg c_1 + ... + deg c_k`. -/
noncomputable def d (k : ℕ) : ℕ := degSum (W k)

@[simp] lemma d_zero : d 0 = 0 := rfl

lemma d_succ (k : ℕ) : d (k + 1) = d k + (letter k).natDegree := by
  rw [d, d, W_succ, degSum_append]; simp

lemma d_strictMono : StrictMono d := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [d_succ]
  exact Nat.lt_add_of_pos_right (natDegree_letter_pos k)

lemma d_one : d 1 = 1 := by
  rw [d_succ, d_zero, zero_add]
  have : letter 0 = X := by
    have h : 0 < (Om 1).length := by simp
    rw [← getElem_Om h]
    simp
  rw [this, natDegree_X]

lemma degree_Q (k : ℕ) : (Q k).degree = (d k : WithBot ℕ) :=
  (degree_continuant (W k) (fun _ h => natDegree_pos_of_mem_W h)).1

lemma natDegree_Q (k : ℕ) : (Q k).natDegree = d k :=
  natDegree_eq_of_degree_eq_some (degree_Q k)

lemma Q_ne_zero (k : ℕ) : Q k ≠ 0 :=
  continuant_ne_zero (W k) (fun _ h => natDegree_pos_of_mem_W h)

/-- `P_k` and `Q_k` are coprime (determinant of the convergent matrix is `±1`). -/
lemma isCoprime_Q_P (k : ℕ) : IsCoprime (Q k) (P k) := by
  have h := det_M (W k)
  rw [det_fin_two] at h
  refine ⟨(-1) ^ (W k).length * M (W k) 1 1, -((-1) ^ (W k).length * M (W k) 0 1), ?_⟩
  have h2 : ((-1 : R) ^ (W k).length) * ((-1) ^ (W k).length) = 1 := by
    rw [← mul_pow]; simp
  unfold Q P
  linear_combination ((-1 : R) ^ (W k).length) * h + h2

lemma d_length_Om (n : ℕ) : d (Om n).length = t n := by
  rw [d, W_length_Om, degSum_Om]

lemma Q_length_Om (n : ℕ) : Q (Om n).length = q n := by
  rw [Q, W_length_Om, M_Om]; rfl

lemma P_length_Om (n : ℕ) : P (Om n).length = p n := by
  rw [P, W_length_Om, M_Om]; rfl

/-- The key identity for intermediate convergents: for `k < K`,
`Q_k P_K - P_k Q_K = ± C`, where `C` (a continuant of the tail) has degree `d_K - d_{k+1}`. -/
lemma cross_identity {k K : ℕ} (h : k < K) :
    ∃ C : R, C ≠ 0 ∧ C.natDegree + d (k + 1) = d K ∧
      Q k * P K - P k * Q K = (-1) ^ k * C := by
  -- split the word `W K` after `k` letters
  set tail : List R := (List.range (K - (k + 1))).map (fun i => letter (k + 1 + i)) with htail
  have hsplit : W K = W k ++ (letter k :: tail) := by
    have e : K = (k + 1) + (K - (k + 1)) := by omega
    conv_lhs => rw [e]
    rw [W, List.range_add, List.map_append, ← W, W_succ, List.map_map, List.append_assoc]
    rfl
  have htpos : ∀ c ∈ tail, 0 < c.natDegree := by
    intro c hc
    rw [htail, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact natDegree_letter_pos _
  refine ⟨M tail 0 0, continuant_ne_zero tail htpos, ?_, ?_⟩
  · have hd : d K = d k + ((letter k).natDegree + degSum tail) := by
      rw [d, hsplit, degSum_append, degSum_cons]; rfl
    rw [natDegree_continuant tail htpos, hd, d_succ]
    ring
  · have hM : M (W K) = M (W k) * M (letter k :: tail) := by rw [hsplit, M_append]
    have hdet : M (W k) 0 0 * M (W k) 1 1 - M (W k) 0 1 * M (W k) 1 0 = (-1) ^ k := by
      rw [← det_fin_two, det_M, length_W]
    have hQK : Q K = M (W k) 0 0 * M (letter k :: tail) 0 0
        + M (W k) 0 1 * M (letter k :: tail) 1 0 := by
      rw [Q, hM, Matrix.mul_apply, Fin.sum_univ_two]
    have hPK : P K = M (W k) 1 0 * M (letter k :: tail) 0 0
        + M (W k) 1 1 * M (letter k :: tail) 1 0 := by
      rw [P, hM, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hQK, hPK, M_cons_10, Q, P]
    linear_combination (M tail 0 0) * hdet

/-! ### Lemma 5 -/

/-- **Lemma 5 (a)**: the degrees of the partial quotients are unbounded. -/
theorem letter_degree_unbounded (L : ℕ) : ∃ k, L < (letter k).natDegree := by
  obtain ⟨c, hc, e⟩ := exists_big_letter L
  obtain ⟨i, hi, hic⟩ := List.getElem_of_mem hc
  refine ⟨i, ?_⟩
  rw [← getElem_Om hi, hic, e]
  exact Nat.lt_pow_self (by norm_num)

/-- **Lemma 5 (b)**: if `d_k ≥ 1` then `(deg c_{k+1})^2 ≤ 2 d_k - 1`. -/
theorem letter_degree_sq_le (k : ℕ) (hk : 1 ≤ d k) :
    (letter k).natDegree ^ 2 + 1 ≤ 2 * d k := by
  obtain ⟨j, hj⟩ := natDegree_letter k
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [hj]; simp only [pow_zero, one_pow]; omega
  -- `c_{k+1}` is not inside the prefix `Ω_{2j}`
  have h1 : (Om (2 * j)).length ≤ k := by
    by_contra hc
    rw [not_le] at hc
    have hm : letter k ∈ Om (2 * j) := by
      rw [← getElem_Om hc]; exact List.getElem_mem hc
    obtain ⟨j', hj', e⟩ := natDegree_of_mem_Om _ _ hm
    rw [hj] at e
    have : j = j' := Nat.pow_right_injective (by norm_num) e
    omega
  -- and the letter just after that prefix is `-T`
  have h2 : letter (Om (2 * j)).length = -X := by
    obtain ⟨m, hm⟩ : ∃ m, 2 * j = m + 1 := ⟨2 * j - 1, by omega⟩
    have e : Om (m + 2) = Om (m + 1) ++ (-X) :: ((Om m).map (· ^ 3) ++ (-X) :: Om (m + 1)) :=
      Om_add_two m
    have hlt : (Om (m + 1)).length < (Om (m + 2)).length := by
      rw [e, List.length_append, List.length_cons]; omega
    rw [hm, ← getElem_Om hlt]
    simp only [e]
    rw [List.getElem_append_right le_rfl]
    simp
  have h3 : (Om (2 * j)).length ≠ k := by
    intro h
    rw [h] at h2
    rw [h2, natDegree_neg_X] at hj
    have : 1 < 3 ^ j := Nat.one_lt_pow (by omega) (by norm_num)
    omega
  have h4 : (Om (2 * j)).length + 1 ≤ k := by omega
  have h5 : t (2 * j) + 1 ≤ d k := by
    have := d_strictMono.monotone h4
    rwa [d_succ, d_length_Om, h2, natDegree_neg_X] at this
  have h6 := two_t_add_one (2 * j)
  rw [hj, ← pow_mul, mul_comm j 2]
  omega

end NumberWall
