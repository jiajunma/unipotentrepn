import CombUnipotent.Analysis.SphericalLowerGram

/-!
# Expansion factors of the adjoint root table

The test function formulation of the multiset identity forgets only the
zero weights. Each nonzero pair of opposite weights contributes one
expanding entry to the diagonal volume estimate on the closed chamber.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open RootDensity Real Finset Matrix

variable {ι : Type*} [Fintype ι] {R : Signature}

/-- The nonzero adjoint weights, with multiplicities. The equality for
all tests is the multiset identity modulo evaluations at zero. -/
def AdjointTable (R : Signature) (ws : Coord R.rank → ι → ℝ) : Prop :=
  ∀ (t : Coord R.rank) (f : ℝ → ℝ), f 0 = 1 →
    (∏ i, f (ws t i)) = R.rootProd (fun x ↦ f x * f (-x)) t

def expansion (x : ℝ) := max 1 (exp (-x))

theorem expansion_pair (x : ℝ) (hx : 0 ≤ x) : expansion x * expansion (-x) = exp x := by
  unfold expansion
  rw [neg_neg, max_eq_left (exp_le_one_iff.mpr (by linarith)),
    max_eq_right (one_le_exp_iff.mpr hx), one_mul]

theorem expansion_power (x : ℝ) (m : ℕ) (hx : 0 ≤ x ∨ m = 0) :
    (expansion x * expansion (-x)) ^ m = exp x ^ m := by
  rcases hx with h | rfl
  · rw [expansion_pair x h]
  · simp

theorem expansion_prod {ws : Coord R.rank → ι → ℝ} (h : AdjointTable R ws)
    {t : Coord R.rank} (ht : t ∈ R.chamber) :
    (∏ i, max 1 (exp (-ws t i))) =
      exp (2 * rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  rw [← R.sum_eq t ht, ← R.exp_product]
  refine Eq.trans (h t expansion (by simp [expansion])) ?_
  apply prod_congr rfl
  intro i _
  have hi : 0 ≤ t i ∨ (R.short = 0 ∧ R.long = 0) := by
    rcases ht.2 i with h | ⟨hs,hpq⟩
    · exact .inl h
    · exact .inr (by simp [Signature.short, Signature.long, hs, hpq])
  have hs : 0 ≤ t i ∨ R.short = 0 := hi.imp_right And.left
  have hl : 0 ≤ 2 * t i ∨ R.long = 0 := hi.imp (by intro; linarith) And.right
  rw [expansion_power _ _ hs, expansion_power _ _ hl]
  congr 2
  apply prod_congr rfl
  intro j hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp (ht.1 i j (mem_Ioi.mp hj))
  dsimp only
  rw [expansion_pair _ (by linarith : 0 ≤ t i + t j),
    expansion_pair _ (by linarith : 0 ≤ t i - t j)]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {m : Type*} [Fintype m] [DecidableEq m] [DecidableEq ι]

/-- Adjoint matrices in a real orthonormal weight basis. The columns of
the frame are an orthonormal basis of the positive nilradical. The identity
for its determinant is the structural Lie group formula for the modular
character of B = AN, with the right translation convention. -/
structure Adjoint (B K : Subgroup G) [LocallyCompactSpace B] (R : Signature)
    (a : Coord R.rank → G) (ι m : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] where
  rep : G →* Matrix ι ι ℝ
  orthogonal : ∀ k : K, (rep k)ᵀ * rep k = 1
  wt : Coord R.rank → ι → ℝ
  table : AdjointTable R wt
  cartan : ∀ t, rep (a t) = diagonal (fun i ↦ exp (wt t i))
  frame : Matrix ι m ℝ
  unit : frameᵀ * frame = 1
  block : B → Matrix m m ℝ
  stable : ∀ b : B, rep b * frame = frame * block b
  modulus : ∀ b, |(block b).det| = (MeasureTheory.Measure.modularCharacter b : ℝ)

namespace Adjoint
variable {a : Coord R.rank → G} (A : Adjoint B K R a ι m)

theorem inverse (t : Coord R.rank) :
    A.rep (a t)⁻¹ = diagonal (fun i ↦ exp (-A.wt t i)) := by
  have h : A.rep (a t) * diagonal (fun i ↦ exp (-A.wt t i)) = 1 := by
    rw [A.cartan, diagonal_mul_diagonal]
    simp only [← exp_add, add_neg_cancel, exp_zero, diagonal_one]
  calc
    _ = A.rep (a t)⁻¹ * (A.rep (a t) * diagonal (fun i ↦ exp (-A.wt t i))) := by
      rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

theorem energy_bound (U : Matrix ι m ℝ) {t : Coord R.rank} (ht : t ∈ R.chamber) :
    VolumeFrame.energy (A.rep (a t)⁻¹ * U) ≤
      exp (2 * rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t)^2 * VolumeFrame.energy U := by
  rw [A.inverse, ← expansion_prod A.table ht]
  exact VolumeFrame.diagonal_bound _ (fun i ↦ (exp_pos _).le) _

end Adjoint
end BMSZ.Analysis.Positive
