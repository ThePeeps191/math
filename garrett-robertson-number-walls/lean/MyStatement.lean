/-
Written by the main session, independently of the formalizing agent: the claim stated from scratch with
only Mathlib notions, then discharged using the library. If this file compiles, the library proves THIS statement.
-/
import Proofs.NumberWall.Main

/-- The sequence, written out literally. -/
def myseq (n : ℕ) : ZMod 3 :=
  if n % 2 = 0 then (-1) ^ (n / 2) * (Nat.choose (4 * (n / 2) + 1) (n / 2) : ZMod 3) else 0

/-- `h` is computed by a finite automaton reading the base-`b` digits of `n`, most significant first. -/
def MyAutomatic {β : Type} (b : ℕ) (h : ℕ → β) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (step : σ → ℕ → σ) (start : σ) (out : σ → β),
    ∀ n : ℕ, h n = out (List.foldl step start (Nat.digits b n).reverse)

/-- `true` iff the N×N Hankel determinant det (s(i+j)) is nonzero in 𝔽₃. -/
def myHankelNonzero (s : ℕ → ZMod 3) (N : ℕ) : Bool :=
  decide (Matrix.det (Matrix.of (fun i j : Fin N => s (i.val + j.val))) ≠ 0)

theorem my_main :
    MyAutomatic 3 myseq ∧ ∀ b : ℕ, 2 ≤ b → ¬ MyAutomatic b (myHankelNonzero myseq) := by
  have hmain := NumberWall.main_theorem_unfolded myseq
    (by intro m; simp [myseq, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)])
    (by intro m; have : (2 * m + 1) % 2 = 1 := by omega
        simp [myseq, this])
  obtain ⟨h1, h2⟩ := hmain
  constructor
  · obtain ⟨σ, hfin, δ, s₀, τ, h⟩ := h1
    haveI := hfin
    exact ⟨σ, Fintype.ofFinite σ, δ, s₀, τ, h⟩
  · intro b hb hauto
    apply h2 b hb
    obtain ⟨σ, hfin, δ, s₀, τ, h⟩ := hauto
    haveI := hfin
    exact ⟨σ, inferInstance, δ, s₀, τ, h⟩

#print axioms my_main

-- Sanity: the statement is not vacuous. Small values of the sequence and of the determinants.
#eval (List.range 12).map myseq
example : myseq 0 = 1 ∧ myseq 2 = 1 ∧ myseq 4 = 0 ∧ myseq 6 = 2 := by decide
example : myHankelNonzero myseq 0 = true ∧ myHankelNonzero myseq 2 = true := by
  refine ⟨by simp [myHankelNonzero], ?_⟩
  simp [myHankelNonzero, Matrix.det_fin_two, myseq]
  decide
-- An obviously automatic sequence IS automatic under MyAutomatic (the definition is satisfiable).
example : MyAutomatic 2 (fun _ => true) := ⟨Unit, inferInstance, fun _ _ => (), (), fun _ => true, fun _ => rfl⟩
