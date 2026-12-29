import CombUnipotent.Theory.JAMSScalarCircle
import CombUnipotent.Theory.JAMSScalarAction
import CombUnipotent.Theory.JAMSQuadratic

/-! # The scalar circle lies in the kernel on every special unitary action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.ScalarCircle

open Orbit Analysis SplitCenter UniversalEnvelopingAlgebra
open UnitaryFock UnitaryFock.Covariant

variable {cv : Bool} {z : Signs} {xs : DualPart} {X : Action (Unitary cv z)}

/-- The original neutral parameter has trace zero. Hence every scalar
multiple of the identity acts by zero in the complexified Lie algebra. -/
theorem zero_scalar {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hs : xs.sum = n)
    (hd : Family.Killed (linearValues xs) d) (w : ℂ) (x : Family.linear.Lie n)
    (hx : x.val = w • (1 : Mat n)) (v : V) : d (ι ℂ x) v = 0 := by
  let e := Quadratic.matrixLie n 1
  have he : x = w • e := Subtype.ext hx
  have h := killed_scalar_generator hd e (identity_in_kernel hs e rfl) v
  rw [he, map_smul, map_smul, LinearMap.smul_apply, h, smul_zero]

theorem lifted_velocity (c : ℝ → Unitary cv z)
    (hm : ∀ t, Signature.projection _ (c t) =
      Matrix.scalar (Signature.Axis (cv, z)) (wind 2 t))
    (i j : Fin (z.1 + z.2)) :
    HasDerivAt (fun t ↦ unitaryMatrix (c t) i j)
      (((2 * Complex.I) • (1 : Mat (z.1 + z.2))) i j) 0 := by
  simp only [unitaryMatrix, hm, scalar_reindex]
  exact scalar_entry_tangent wind_derivative i j

theorem scalar_action_trivial (h : SpecialA unitaryMatrix xs X) (c : ℝ → Unitary cv z)
    (hc : OpenCell.Compact.Direction c)
    (hm : ∀ t, Signature.projection _ (c t) =
      Matrix.scalar (Signature.Axis (cv, z)) (wind 2 t)) (t : ℝ) :
    X.act (c t) = 1 := by
  obtain ⟨hv, _, d, hcw, hd, hk⟩ := h
  obtain ⟨x, hx, hder⟩ := hd c hc
  have he : x.val = (2 * Complex.I) • (1 : Mat (z.1 + z.2)) :=
    Matrix.ext fun i j ↦ (hx i j).unique (lifted_velocity c hm i j)
  have hzero := zero_scalar ((Counting.ComplexGroups.valid_A _ _).mp hv).2.2 hk _ x he
  have : PolynormableSpace ℂ X.V := hcw.1
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  refine operator_of_coefficients X c hc.zero ?_ t
  intro v L
  refine constant_coefficient (fun s ↦ L (X.act (c s) v)) ?_
  intro s
  apply derivative_from_shift
  rw [← coefficient_shift X c hc.add v L s]
  simpa only [hzero, map_zero] using hder (X.act (c s) v) L

end BMSZ.Theory.Paper.JAMS.ScalarCircle
