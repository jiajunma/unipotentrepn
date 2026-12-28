import CombUnipotent.Theory.WavefrontFrameDerivative

/-! # Evaluation on the three families of coordinate vectors -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

variable {ι κ : Type} (hp : Isotropic C P)
  (k : realRadical C P → C.compactGroup) (n : E → Chart (middle C P))

variable {k n hp} {p : BranchDomain C P E} {a : FlagVelocity C P}
    (h : TangentRegular hp (chart.symm (n p.2.1)) (chart.symm (slicePoint hp n p)))

theorem sectionPoint_frame (ha : a.At k p.2.2) (hn : DifferentiableAt ℝ n p.2.1)
    (d : Basis ι ℝ (realRadical C P)) (b : Basis κ ℝ E)
    (v : κ → orbitTangent hp.adapted.space (chart.symm (n p.2.1)))
    (hv : ∀ i, fderiv ℝ n p.2.1 (b i) = (v i).val) (i : ι ⊕ κ ⊕ ι) :
    fderiv ℝ (sectionPoint hp k n) p ((d.prod (b.prod d)) i) =
      (orbitTransport (k p.2.2) _ (h.frame a d v i)).val := by
  rw [sectionPoint_deriv hp ha hn,orbitTransport_val]
  apply congrArg (compactConj (k p.2.2))
  rcases i with (i|i|i)
  · rw [TangentRegular.frame,h.vertical_apply,Basis.prod_apply]
    change middleOperator hp (fderiv ℝ n p.2.1 0) + (d i).val +
      orbitDifferential _ (a.lift 0).val = _
    rw [map_zero,map_zero,map_zero,Submodule.coe_zero,map_zero,zero_add,add_zero]
  · rw [TangentRegular.frame,h.middle_apply,Basis.prod_apply]
    change middleOperator hp (fderiv ℝ n p.2.1 ((b.prod d) (.inl i)).1) + (0 : realRadical C P).val +
      orbitDifferential _ (a.lift ((b.prod d) (.inl i)).2).val = _
    rw [Basis.prod_apply]
    change middleOperator hp (fderiv ℝ n p.2.1 (b i)) + (0 : realRadical C P).val +
      orbitDifferential _ (a.lift 0).val = _
    rw [hv,map_zero,Submodule.coe_zero,Submodule.coe_zero,map_zero,add_zero,add_zero]
  · rw [TangentRegular.frame,Basis.prod_apply]
    change middleOperator hp (fderiv ℝ n p.2.1 ((b.prod d) (.inr i)).1) + (0 : realRadical C P).val +
      orbitDifferential _ (a.lift ((b.prod d) (.inr i)).2).val = _
    rw [Basis.prod_apply]
    change middleOperator hp (fderiv ℝ n p.2.1 0) + (0 : realRadical C P).val +
      orbitDifferential _ (a.lift (d i)).val = _
    rw [map_zero,map_zero,Submodule.coe_zero,add_zero,zero_add]
    rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
