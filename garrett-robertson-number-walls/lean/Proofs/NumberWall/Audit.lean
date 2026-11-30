/-
  Audit file: prints the final statements and the axioms they depend on.
  Run with `lake env lean Proofs/NumberWall/Audit.lean` after `lake build`.
-/
import Proofs.NumberWall.Wall

open NumberWall

-- the three definitions occurring in `main_theorem`
#print NumberWall.a
#print NumberWall.Hankel
#print NumberWall.IsAutomatic
#check @a_even
#check @a_odd

-- small sanity check of the definitions: a_0 .. a_6 = 1,0,1,0,0,0,2
example : (List.range 7).map a = [1, 0, 1, 0, 0, 0, 2] := by decide

-- the final theorems
#check @main_theorem
#check @main_theorem_unfolded
#check @det_Hankel_ne_zero_iff
#check @f_equation
#check @isAutomatic_iff_finite_kernel
#check @hseq_kernel_infinite
#check @Delta_mod_not_automatic

#print axioms main_theorem
#print axioms main_theorem_unfolded
#print axioms det_Hankel_ne_zero_iff
#print axioms f_equation
#print axioms Nmat_rec
#print axioms isAutomatic_iff_finite_kernel
#print axioms hseq_kernel_infinite
#print axioms Delta_mod_not_automatic

/-! ### Corollary A (the number wall) -/

#print NumberWall.wall
#check @wall_row_zero
#check @wall_diag
#check @wall_diag_eq_or_neg
#check @wall_diag_eq_zero_iff
#check @wall_diag_not_automatic
#check @wall_not_automatic_GR
#check @wall_not_automatic_2d
#check @wall_shift
#check @wall_not_automatic_GR_indexed_from_one
#check @a_coding_of_fixedPoint
#check @shifted_coding_of_fixedPoint
#check @isAutomatic_iff_coding_of_fixedPoint

-- The padding used in `wall_not_automatic_2d`: base 3, `(m, n) = (1, 5)` reads `(0,1), (1,2)`.
example :
    List.zip
      ((Nat.digits 3 1).reverse.leftpad (max (Nat.digits 3 1).length (Nat.digits 3 5).length) 0)
      ((Nat.digits 3 5).reverse.leftpad (max (Nat.digits 3 1).length (Nat.digits 3 5).length) 0)
      = [(0, 1), (1, 2)] := by
  simp [List.leftpad]

lemma wall_zero_seq (m n : ℕ) : wall (fun _ => 0) m n = 0 := by
  unfold wall
  exact Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) fun _ => rfl

-- Non-vacuity: the notion excluded in `wall_not_automatic_GR` is satisfied by the zero wall.
example :
    ∃ (k l k' l' : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ l) (hk' : 1 ≤ k') (hl' : 1 ≤ l')
        (A : Type) (_ : Finite A) (φ : A → Fin k → Fin l → A) (T : ℕ → ℕ → A)
        (code : A → Fin k' → Fin l' → ZMod 3),
      (∀ (i j : ℕ) (r : Fin k) (c : Fin l), T (k * i + r.val) (l * j + c.val) = φ (T i j) r c) ∧
      (∀ m n : ℕ, m ≤ n →
        wall (fun _ => 0) m n =
          code (T ((m + n) / k') ((n - m) / 2 / l'))
            ⟨(m + n) % k', Nat.mod_lt _ hk'⟩ ⟨(n - m) / 2 % l', Nat.mod_lt _ hl'⟩) :=
  ⟨2, 2, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl, Unit, inferInstance, fun _ _ _ => (),
    fun _ _ => (), fun _ _ _ => 0, fun _ _ _ _ => rfl, fun m n _ => wall_zero_seq m n⟩

-- Non-vacuity: the notion excluded in `wall_not_automatic_2d` is satisfied by the zero wall.
example :
    ∃ (k : ℕ) (_ : 2 ≤ k) (σ : Type) (_ : Finite σ) (δ : σ → ℕ × ℕ → σ) (s₀ : σ)
        (τ : σ → ZMod 3),
      ∀ m n : ℕ, m ≤ n →
        wall (fun _ => 0) m n = τ (List.foldl δ s₀
          (List.zip
            ((Nat.digits k m).reverse.leftpad
              (max (Nat.digits k m).length (Nat.digits k n).length) 0)
            ((Nat.digits k n).reverse.leftpad
              (max (Nat.digits k m).length (Nat.digits k n).length) 0))) :=
  ⟨2, le_rfl, Unit, inferInstance, fun _ _ => (), (), fun _ => 0,
    fun m n _ => wall_zero_seq m n⟩

#print axioms wall_diag
#print axioms wall_diag_eq_or_neg
#print axioms wall_diag_eq_zero_iff
#print axioms wall_diag_not_automatic
#print axioms wall_not_automatic_GR
#print axioms wall_not_automatic_2d
#print axioms wall_shift
#print axioms wall_not_automatic_GR_indexed_from_one
#print axioms a_coding_of_fixedPoint
#print axioms shifted_coding_of_fixedPoint
#print axioms isAutomatic_iff_coding_of_fixedPoint
