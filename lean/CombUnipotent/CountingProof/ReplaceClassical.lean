import CombUnipotent.CountingProof.StandardModels
import CombUnipotent.CountingProof.VolumeProduct
import CombUnipotent.CountingProof.Relevant

/-! # The bilinear cases of Counting Definition 6.9 and (6.23)

Use the two actual indices of the good space. The bad input in (6.19)
is orthogonal in types C and C*, whereas the replacement is symplectic.
In type B its second index decreases by one. Both orientations of every
nonempty real orthogonal block are allowed.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis Module DualPart

variable {s : Kind} {k : ℕ} {z : Signs} {xs : DualPart}
  {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W]

/-- The bad label in (6.15) for the six bilinear cases. -/
def badKind : Kind → Kind
  | .C => .D
  | .Cstar => .Dstar
  | t => t

/-- The original bad block of (6.19), before modification. -/
def badIndices (s : Kind) (k : ℕ) : Signs := (k, k + if s = .B then 1 else 0)

theorem bad_ok (s : Kind) (k : ℕ) : RowOK (badKind s) (badIndices s k) := by
  cases s <;> simp [badKind, badIndices, RowOK, oddFree, quaternionic]

theorem balanced_ok (h : quaternionic s → k % 2 = 0) : RowOK s (k, k) := by
  unfold RowOK
  split
  · exact fun hq ↦ ⟨h hq, h hq⟩
  · rfl

/-- In the [B]-class the even-dimensional member has signature (k,k). -/
def replacement (s : Kind) (k : ℕ) := model s (k, k)

theorem replacement_dim (h : quaternionic s → k % 2 = 0) :
    finrank ℂ (RowModel.model s (k, k)).V = 2*k := by
  rw [RowModel.dimension (balanced_ok h), two_mul]

theorem replacement_split (h : quaternionic s → k % 2 = 0) :
    (replacement s k).toFormSpace.Split := by
  rw [FormSpace.split_iff, replacement, model_indices (balanced_ok h)]
  exact ⟨rfl, fun he ↦ h (by subst s; rfl)⟩

theorem original_dim (B : ClassicalData (badKind s) U)
    (hb : B.form.indices ⊤ = badIndices s k) :
    finrank ℂ U = 2*k + if s = .B then 1 else 0 := by
  rw [← B.dimension, hb, badIndices]
  dsimp
  omega

/-- The dimension relation is stated without truncated subtraction. -/
theorem modified_dim (B : ClassicalData (badKind s) U)
    (hb : B.form.indices ⊤ = badIndices s k) (h : quaternionic s → k % 2 = 0) :
    finrank ℂ (RowModel.model s (k, k)).V + (if s = .B then 1 else 0) = finrank ℂ U := by
  rw [replacement_dim h, original_dim B hb]

/-- On the corrected admissible range this is an isomorphism of the
original oriented spaces, with arbitrary representatives for V and Vg. -/
theorem classical_6_23 (X : ClassicalData s V) (G : ClassicalData s W)
    (h : DualOrbit xs (root s)) (hf : Fits xs s (X.form.indices ⊤))
    (hg : G.form.indices ⊤ = reduced xs s (X.form.indices ⊤)) :
    let k := nb xs s
    let B := replacement s k
    B.toFormSpace.Split ∧
      ∃ he : Even (finrank ℂ (RowModel.model s (k, k)).V), ∃ e, (B.product G he).Preserves X e := by
  have hq := nb_even h
  have he := replacement_dim hq
  refine ⟨replacement_split hq, by rw [he]; exact even_two_mul _, ?_⟩
  rw [ClassicalData.classify]
  change ((replacement s (nb xs s)).toFormSpace.product G.toFormSpace).form.indices ⊤ = _
  rw [FormSpace.product_indices, replacement, model_indices (balanced_ok hq), hg]
  exact Prod.ext (Nat.add_sub_of_le hf.1) (Nat.add_sub_of_le hf.2)

/-- The two input blocks exist on their own matrix models in (6.19);
their new product is isomorphic to the given space. -/
theorem classical_blocks (X : ClassicalData s V)
    (h : DualOrbit xs (root s)) (hd : finrank ℂ V = orbitDim xs (root s))
    (hf : Fits xs s (X.form.indices ⊤)) :
    let k := nb xs s
    let w := reduced xs s (X.form.indices ⊤)
    let Y := model (badKind s) (badIndices s k)
    let G := model s w
    let B := replacement s k
    Y.form.indices ⊤ = badIndices s k ∧ G.form.indices ⊤ = w ∧
      finrank ℂ (RowModel.model s w).V = orbitDim (good xs s) (root s) ∧
      finrank ℂ (RowModel.model s (k, k)).V + (if s = .B then 1 else 0) =
        finrank ℂ (RowModel.model (badKind s) (badIndices s k)).V ∧
      B.toFormSpace.Split ∧
      ∃ he : Even (finrank ℂ (RowModel.model s (k, k)).V), ∃ e, (B.product G he).Preserves X e := by
  have hz : Form xs s (X.form.indices ⊤) := ⟨X.dimension.trans hd, X.allowed⟩
  have hw := reduced_form h hz hf
  have hb := model_indices (bad_ok s (nb xs s))
  have hg := model_indices hw.allowed
  exact ⟨hb, hg, (RowModel.dimension hw.allowed).trans hw.dimension, modified_dim _ hb (nb_even h),
    classical_6_23 X _ h hf hg⟩

end BMSZ.Counting.Standard
