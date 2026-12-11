import Mathlib

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal BigOperators

abbrev TongXFreezing.CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev TongXFreezing.RMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev TongXFreezing.Block (d : ℕ) := Fin ((d + 1) / 2)

def TongXFreezing.blockOf {d : ℕ} (i : Fin d) : Block d := by
  refine ⟨min i.val (d - 1 - i.val), ?_⟩
  have hi := i.isLt
  by_cases h : i.val ≤ d - 1 - i.val
  · rw [min_eq_left h]
    omega
  · have h' : d - 1 - i.val ≤ i.val := by omega
    rw [min_eq_right h']
    omega

def TongXFreezing.xState {d : ℕ} (ρ : CMatrix d) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∀ i j, blockOf i ≠ blockOf j → ρ i j = 0

def TongXFreezing.isRealChannel {d : ℕ} (Φ : CMatrix d → CMatrix d) : Prop :=
  ∃ (r : ℕ) (K : Fin r → CMatrix d),
    (∀ k i j, (K k i j).im = 0) ∧
    (∑ k, (K k).conjTranspose * K k) = 1 ∧
    ∀ X, Φ X = ∑ k, K k * X * (K k).conjTranspose

def TongXFreezing.pureBlockVector {d : ℕ} (s : Block d) (v : Fin d → ℂ) : Prop :=
  (∀ i, blockOf i ≠ s → v i = 0) ∧
  (∑ i, Complex.normSq (v i)) = 1 ∧
  ((∃ i j, i ≠ j ∧ blockOf i = s ∧ blockOf j = s) →
    ∃ i j, blockOf i = s ∧ blockOf j = s ∧ (v i * star (v j)).im ≠ 0)

noncomputable def TongXFreezing.probe {d : ℕ} (w : Block d → ℝ)
    (v : Block d → Fin d → ℂ) : CMatrix d :=
  Matrix.of fun i j => ∑ s, (w s : ℂ) * (v s i * star (v s j))

noncomputable def TongXFreezing.imaginarity {d : ℕ} (α β : ℝ) (ρ : CMatrix d) : ℝ :=
  let ρbar : CMatrix d := Matrix.of fun i j => star (ρ i j)
  (1 - (((ρ ^ α) * (ρbar ^ (1 - α))).trace.re) ^ β) / ((1 - α) * β)

def TongXFreezing.orthogonal {d : ℕ} (U : RMatrix d) : Prop :=
  U.transpose * U = 1 ∧ U * U.transpose = 1

def TongXFreezing.blockPermutation {d : ℕ}
    (σ : Equiv.Perm (Block d)) (U : RMatrix d) : Prop :=
  orthogonal U ∧
  (∀ i j, blockOf i ≠ σ (blockOf j) → U i j = 0) ∧
  (∀ i, i.val + i.val + 1 = d → σ (blockOf i) = blockOf i ∧ U i i = 1)

def TongXFreezing.correlation {d : ℕ} (G : Matrix (Block d) (Block d) ℝ) : Prop :=
  G.PosSemidef ∧ ∀ s, G s s = 1

noncomputable def TongXFreezing.conjugateBy {d : ℕ} (U : RMatrix d) (X : CMatrix d) : CMatrix d :=
  let W : CMatrix d := Matrix.of fun i j => (U i j : ℂ)
  W * X * W.conjTranspose

noncomputable def TongXFreezing.gramMultiplier {d : ℕ} (G : Matrix (Block d) (Block d) ℝ)
    (X : CMatrix d) : CMatrix d :=
  Matrix.of fun i j => (G (blockOf i) (blockOf j) : ℂ) * X i j

noncomputable def TongXFreezing.pinching {d : ℕ} (X : CMatrix d) : CMatrix d :=
  Matrix.of fun i j => if blockOf i = blockOf j then X i j else 0

open TongXFreezing in
def wishpool_target_prop : Prop :=
  (∀ (d : ℕ), 1 ≤ d → ∀ (α β : ℝ), 0 < α → α < 1 → 0 < β → β ≤ 1 →
    ∀ (w : Block d → ℝ), (∀ s, 0 < w s) → (∑ s, w s) = 1 →
    ∀ (Φ : CMatrix d → CMatrix d),
      ((isRealChannel Φ ∧ (∀ ρ, xState ρ → xState (Φ ρ)) ∧
        (∀ v : Block d → Fin d → ℂ, (∀ s, pureBlockVector s (v s)) →
          imaginarity α β (Φ (probe w v)) = imaginarity α β (probe w v))) ↔
        ∃ (σ : Equiv.Perm (Block d)) (U : RMatrix d) (G : Matrix (Block d) (Block d) ℝ),
          blockPermutation σ U ∧ correlation (d := d) G ∧
            ∀ X, Φ X = conjugateBy U (gramMultiplier G X))) ∧
  (∀ (d : ℕ), 1 ≤ d → ∀ (Φ : CMatrix d → CMatrix d)
      (σ : Equiv.Perm (Block d)) (U : RMatrix d) (G : Matrix (Block d) (Block d) ℝ),
    blockPermutation σ U → correlation (d := d) G →
    (∀ X, Φ X = conjugateBy U (gramMultiplier G X)) →
    (((∃ V : RMatrix d, orthogonal V ∧ ∀ X, Φ X = conjugateBy V X) ↔ G.rank = 1) ∧
      (1 < G.rank → ∃ s t, s ≠ t ∧ |G s t| < 1))) ∧
  (∀ (d : ℕ), 2 ≤ (d + 1) / 2 →
    isRealChannel (@pinching d) ∧
    (∀ (X : CMatrix d), pinching X = gramMultiplier (1 : Matrix (Block d) (Block d) ℝ) X) ∧
    (∀ ρ, xState ρ → pinching ρ = ρ) ∧
    (∀ (X : CMatrix d) i j, blockOf i ≠ blockOf j → pinching X i j = 0) ∧
    ¬ (∃ V : RMatrix d, orthogonal V ∧ ∀ X, pinching X = conjugateBy V X))
