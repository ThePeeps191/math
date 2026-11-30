/-
Written by the main session from the PDF of Garrett–Robertson (arXiv:2405.14454v2), independently of the formalizing
agent. Def 2.2: number wall entry = det (s_{i-j+n})_{0≤i,j≤m}.  Def 3.8: coding of a fixed point of a uniform
2D [k,l]-morphism.  Def 3.9: Pmap(x)_{m,n} = x_{m+n, ⌊(n-m)/2⌋}.  Conjecture 5.1 says: for an automatic sequence over
F_q the wall is (2D) automatic.  We state: our sequence is 3-automatic AND its wall admits no such description.
-/
import Proofs.NumberWall.Wall
import MyStatement

def myWall (s : ℕ → ZMod 3) (m n : ℕ) : ZMod 3 :=
  Matrix.det (Matrix.of (fun i j : Fin (m + 1) => s (n + i.val - j.val)))

/-- A "number wall coding of a 2D fixed point" for the wall of `s`, on the cone `m ≤ n`. -/
def PaperAutomaticWall (s : ℕ → ZMod 3) : Prop :=
  ∃ (k l k' l' : ℕ), 2 ≤ k ∧ 2 ≤ l ∧ 0 < k' ∧ 0 < l' ∧
  ∃ (Alph : Type) (_ : Fintype Alph) (φ : Alph → Fin k → Fin l → Alph) (T : ℕ → ℕ → Alph)
    (code : Alph → ℕ → ℕ → ZMod 3),
    (∀ (i j : ℕ) (r : Fin k) (c : Fin l), T (k * i + r.val) (l * j + c.val) = φ (T i j) r c) ∧
    (∀ m n : ℕ, m ≤ n →
      let I := m + n
      let J := (n - m) / 2
      myWall s m n = code (T (I / k') (J / l')) (I % k') (J % l'))

theorem my_corollaryA : MyAutomatic 3 myseq ∧ ¬ PaperAutomaticWall myseq := by
  refine ⟨my_main.1, ?_⟩
  rintro ⟨k, l, k', l', hk, hl, hk', hl', Alph, hfin, φ, T, code, hfix, hwall⟩
  haveI := hfin
  have heven : ∀ m : ℕ, myseq (2 * m) = (-1) ^ m * (Nat.choose (4 * m + 1) m : ZMod 3) := by
    intro m; simp [myseq, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  have hodd : ∀ m : ℕ, myseq (2 * m + 1) = 0 := by
    intro m; have : (2 * m + 1) % 2 = 1 := by omega
    simp [myseq, this]
  apply NumberWall.wall_not_automatic_GR myseq heven hodd
  refine ⟨k, l, k', l', hk, hl, hk', hl', Alph, inferInstance, φ, T,
    (fun x r c => code x r.val c.val), hfix, ?_⟩
  intro m n hmn
  exact hwall m n hmn

#print axioms my_corollaryA

-- Sanity: my wall has the sequence itself as row 0, and the excluded notion is satisfiable (zero sequence).
example (s : ℕ → ZMod 3) (n : ℕ) : myWall s 0 n = s n := by simp [myWall, Matrix.det_fin_one]
example : PaperAutomaticWall (fun _ => 0) := by
  refine ⟨2, 2, 1, 1, le_rfl, le_rfl, Nat.one_pos, Nat.one_pos, Unit, inferInstance,
    fun _ _ _ => (), fun _ _ => (), fun _ _ _ => 0, fun _ _ _ _ => rfl, ?_⟩
  intro m n _
  simp only [myWall]
  exact Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) (fun j => rfl)
