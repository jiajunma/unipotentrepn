import CombUnipotent.Howe.TraceEquation
import CombUnipotent.Howe.RealCharts

/-!
# The trace equations in the native product chart

All choices of generators giving the scalar derivatives on the
coordinate lines agree with the derived action on this real basis.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Theory.GoodOscillator
open scoped Classical Matrix.Norms.Operator

variable {S : ClassicalGroup} {d : S.CoverData}

abbrev realBasis (S : ClassicalGroup) : Module.Basis (Fin (rank S)) ℝ (real S.space) :=
  Module.finBasis ℝ (real S.space)

theorem basis_axis (i : Fin (rank S)) : basis S (axis i) = realBasis S i := by
  simp [basis,axis,realBasis,Module.Basis.equivFun_symm_apply,Pi.single_apply]

theorem chart_velocity (d : S.CoverData) (i : Fin (rank S)) :
    HasDerivAt (S.native.represent ∘ (coordinates d).d i)
      (matrices S.space (realBasis S i).val) 0 := by
  have he : S.native.represent ∘ (coordinates d).d i =
      fun t ↦ NormedSpace.exp (t • matrices S.space (realBasis S i).val) := by
    funext t
    have h : S.native.represent ((coordinates d).d i t) =
        NormedSpace.exp (t • matrixLie S (axis i)) := (coordinates d).spec (axis i) t
    rw [matrixLie_apply,basis_axis] at h
    exact h
  rw [he]
  exact Analysis.Positive.ClassicalRoots.Native.variation _

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : S.G →* (E →L[ℂ] E)}
  {D : Fin (rank S) → E →L[ℂ] E}

theorem chart_generator [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
    (w : WeakAction (S := S) π) (h : ∀ i, Generates π ((coordinates d).d i) (D i))
    (i : Fin (rank S)) : (D i).toLinearMap = Theta.derived d w (realBasis S i) := by
  apply LinearMap.ext
  intro x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he := h i x L 0
  have hd := (coordinates d).dir (axis i)
  have hz : (coordinates d).d i 0 = 1 := hd.zero
  rw [hz,map_one,one_apply_eq_self] at he
  exact he.unique (WeakAction.along_test d w x L hd
    (X := Theory.GoodIntegral.Generation.toTangent S (realBasis S i)) (chart_velocity d i))

theorem chart_equation (a : CasselmanWallach d π)
    (h : ∀ i, Generates π ((coordinates d).d i) (D i)) {m : ℕ} (hm : 0 < m) :
    ∃ r : ℕ, 0 < r ∧ Expansion (fun i ↦ (D i).toLinearMap) (m*r) 0
      ((traceFunction S.sig (realBasis S) m)^r) := by
  have := a.poly
  have := a.separated
  have := Analysis.SectionTen.Moment.separating (X := E)
  let w := a.toSmoothModerate.weakAction
  rw [show (fun i ↦ (D i).toLinearMap) = (fun i ↦ Theta.derived d w (realBasis S i))
    from funext (chart_generator w h)]
  exact trace_equation _ a w hm

end BMSZ.Howe.Scale
