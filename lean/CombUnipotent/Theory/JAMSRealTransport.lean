import CombUnipotent.Theory.JAMSSplitTransport

/-! # The weak derivatives and conjugation laws on the real general linear group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis InducedUnitary

/-- The derivative is taken over the reals before entrywise complexification. -/
def Tangent (c : ℝ → RealGL 2) (Y : RealTwoMat) : Prop :=
  ∀ i j, HasDerivAt (fun t ↦ (c t).val i j) (Y i j) 0

theorem rot_tangent : Tangent rotGL splitK := rotation_tangent

theorem torus_tangent : Tangent torusGL splitH := by
  intro i j
  simp_rw [torus_val]
  exact diagonal_tangent i j

theorem low_tangent : Tangent lowGL splitF := by
  intro i j
  simp_rw [low_val]
  exact lower_tangent i j

theorem up_tangent : Tangent upGL splitE := upper_tangent

theorem tangent_conjugate {c : ℝ → RealGL 2} {Y : RealTwoMat} (hc : Tangent c Y)
    (r : RealGL 2) :
    Tangent (fun t ↦ r * c t * r⁻¹) (r.val * Y * (r⁻¹).val) :=
  matrix_conjugate_tangent r.val (r⁻¹).val Y (fun t ↦ (c t).val) hc

variable {X : Action (RealGL 2)} {d : Family.linear.U 2 →ₐ[ℂ] Module.End ℂ X.V}
    {c : ℝ → RealGL 2} {Y : RealTwoMat}

theorem real_flow (hd : Differentiates realMatrix X d)
    (hc : OpenCell.Compact.Direction c) (hY : Tangent c Y) :
    WeakFlow (fun t ↦ operators X (c t)) (rootAction X d Y) :=
  matrix_flow hd c hc (Y.map Complex.ofReal) (fun i j ↦ (hY i j).ofReal_comp)

theorem real_transport [SeparatingDual ℂ X.V] (hd : Differentiates realMatrix X d)
    (hc : OpenCell.Compact.Direction c) (hY : Tangent c Y) (g : RealGL 2) :
    Transports X d g g Y :=
  conjugate_flow X c g (real_flow hd hc hY)
    (real_flow hd (conjugate_direction hc g) (tangent_conjugate hY g))

end BMSZ.Theory.Paper.JAMS.RankTwo
