import CombUnipotent.Theory.JAMSMinimalDirections

/-! # Matrix units and velocities for the two mixed directions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology
open BMSZ.Theory.UnitaryLift
open scoped Matrix
open BMSZ.Theory.Paper.JAMS.Highest

theorem minimal_opposite_single {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (ε : ι → ℂ) (h : ε
    i = -ε j) :
    (Matrix.diagonal ε) * (Matrix.single i j 1 : Matrix ι ι ℂ) = -((Matrix.single i j 1 : Matrix
      ι ι ℂ) * (Matrix.diagonal ε)) := by
  apply Matrix.ext
  intro a b
  rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
  by_cases hi : i = a
  · by_cases hj : j = b
    · subst a
      subst b
      simp [Matrix.single_apply, h]
    · simp [Matrix.single_apply, hj]
  · simp [Matrix.single_apply, hi]

theorem minimal_standard_signs (z : Signs) :
    ∀ i j, Covariant.sign (finSumFinEquiv.symm ((fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i :
      Fin z.1 ⊕ Fin z.2)) i) : Fin z.1 ⊕ Fin z.2) = -Covariant.sign (finSumFinEquiv.symm ((fun j
      : Fin z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2)) j) : Fin z.1 ⊕ Fin z.2) := by
  intro i j
  simp only [Equiv.symm_apply_apply, Covariant.sign, Sum.elim_inl, Sum.elim_inr, neg_neg]

theorem minimal_velocity_action {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (i j : Fin (z.1+z.2)) (u : ℂ) :
    signedAction X d (mixedVelocity cv z i j u) = u • d (generator i j) + conj u • d (generator
      j i) := by
  unfold mixedVelocity
  simp only [map_add, map_smul, signed_entry, Equiv.apply_symm_apply]

theorem minimal_velocity_flow {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) (A
    : Signature.Sq (cv,z)) (h : ℝ → Unitary cv z) (hc : OpenCell.Compact.Direction h) (he : ∀ t,
    Signature.projection (cv,z) (h t) = (realUnitExp (t • A)).val) :
    WeakFlow (fun t ↦ operators X (h t)) (signedAction X d A) := by
  apply covariant_signed_flow hd h hc A
  have e : Signature.projection (cv,z) ∘ h = fun t : ℝ ↦ (realUnitExp (t • A)).val := funext he
  rw [e]
  exact real_exp_deriv A

theorem minimal_velocity_imaginary {V : Type} [AddCommGroup V] [Module ℂ V] (R F : Module.End ℂ V)
    :
    Complex.I • R + conj Complex.I • F = Complex.I • (R-F) := by
  rw [Complex.conj_I, neg_smul, smul_sub, sub_eq_add_neg]

theorem minimal_velocity_metric {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (ε : ι → ℂ) (u :
    ℂ) (h : (Matrix.diagonal ε) * (Matrix.single i j 1 : Matrix ι ι ℂ) = -((Matrix.single i j 1 :
    Matrix ι ι ℂ) * (Matrix.diagonal ε))) (k : (Matrix.diagonal ε) * (Matrix.single j i 1 : Matrix
    ι ι ℂ) = -((Matrix.single j i 1 : Matrix ι ι ℂ) * (Matrix.diagonal ε))) :
    (Matrix.diagonal ε) * (u • (Matrix.single i j 1 : Matrix ι ι ℂ) + conj u • (Matrix.single j
      i 1 : Matrix ι ι ℂ)) = -(u • (Matrix.single i j 1 : Matrix ι ι ℂ) + conj u •
      (Matrix.single j i 1 : Matrix ι ι ℂ)) * (Matrix.diagonal ε) := by
  simp only [mul_add, add_mul, neg_mul, mul_smul_comm, smul_mul_assoc, h, k, smul_neg, neg_add]

theorem minimal_velocity_real {V : Type} [AddCommGroup V] [Module ℂ V] (R F : Module.End ℂ V) :
    (1:ℂ) • R + conj (1:ℂ) • F = R + F := by rw [map_one,one_smul,one_smul]

theorem minimal_velocity_star {cv : Bool} {z : Signs} (i j : Fin (z.1+z.2)) (u : ℂ) :
    (mixedVelocity cv z i j u)ᴴ = mixedVelocity cv z i j u := by
  unfold mixedVelocity
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_single,
    star_one, starRingEnd_apply, star_star]
  exact add_comm _ _

end BMSZ.Theory.Paper.JAMS
