import CombUnipotent.Howe.ComplexBracket
import CombUnipotent.Analysis.ThetaDerived
import CombUnipotent.Theory.GoodOscillatorBracket

/-!
# Differentiating the smooth action in the classical matrix algebra

The tangent coordinates used to differentiate the group law come from
the given matrix model. The trace-dual coordinates in the filtration
are the same operators on the noncompact summand.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis Analysis.Polar.Lie Analysis.RootDensity
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Fock.Schrodinger Analysis.StarExact.Decay
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open Theory.GoodOscillator Theory.GoodIntegral.Generation
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)}
  (d : S.CoverData) (w : WeakAction (S := S) π)

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem tangent_commutator (x y : real S.space) :
    toTangent S (realBracket x y) = commutator d (toTangent S x) (toTangent S y) := by
  apply Subtype.ext
  change matrices S.space (x.val * y.val - y.val * x.val) =
    matrices S.space x.val * matrices S.space y.val - matrices S.space y.val * matrices S.space x.val
  rw [map_sub,map_mul,map_mul]

def infinitesimalAction : S.space.g →ₗ[ℂ] Module.End ℂ E :=
  extendReal (Theta.derived d w)

theorem infinitesimal_real (x : real S.space) :
    infinitesimalAction d w (realInclusion S.space x) = Theta.derived d w x :=
  extendReal_apply _ _

theorem infinitesimal_bracket (a b : S.space.g) :
    infinitesimalAction d w (bracket a b) =
      infinitesimalAction d w a * infinitesimalAction d w b -
        infinitesimalAction d w b * infinitesimalAction d w a := by
  apply complex_bracket
  intro x y
  simp only [infinitesimal_real]
  apply LinearMap.ext
  intro u
  change WeakAction.operator d w (toTangent S (realBracket x y)) u = _
  rw [tangent_commutator d]
  exact WeakAction.bracket d w _ _ u

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem direction_expansion (u : Coordinate S.V) :
    HC.direction S.space u = ∑ i, coefficients S.space u i •
      realInclusion S.space ⟨(vectors S.space i).val,(vectors S.space i).prop.1,vectors_real i⟩ := by
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact (coefficients_sum u).symm

theorem infinitesimal_direction (u : Coordinate S.V) :
    infinitesimalAction d w (HC.direction S.space u) = (derivative d w).act u := by
  rw [direction_expansion,map_sum]
  simp only [map_smul,infinitesimal_real]
  rfl

end BMSZ.AC
