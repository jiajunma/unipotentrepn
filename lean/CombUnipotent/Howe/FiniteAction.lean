import CombUnipotent.Howe.InfinitesimalAction
import CombUnipotent.Howe.FiniteDirections
import CombUnipotent.Howe.SmoothCoordinates

/-!
# Restriction of the differential to compact-finite vectors

The invariant subspace argument on the real form uses the given
compact-finite span and the derivatives of the prescribed native paths.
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

variable (h : SmoothModerate S π)

include h in
theorem infinitesimal_mem (a : S.space.g) {x : E} (hx : x ∈ FinitePart S π) :
    infinitesimalAction d w a x ∈ FinitePart S π := by
  have := h.separated
  let M : HarishChandra.Parts (π := π) S.native.K.subtype (derivative d w) :=
    ⟨_,h.finite_stable d (derivative d w)⟩
  obtain ⟨b,c,rfl⟩ := real_split a
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    infinitesimal_real,infinitesimal_real]
  exact (FinitePart S π).add_mem (Theta.derived_mem d w M b hx)
    ((FinitePart S π).smul_mem _ (Theta.derived_mem d w M c hx))

def finiteAction : S.space.g →ₗ[ℂ] Module.End ℂ (FinitePart S π) where
  toFun a := ((infinitesimalAction d w a).comp (FinitePart S π).subtype).codRestrict _
    fun x ↦ infinitesimal_mem d w h a x.prop
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_add (infinitesimalAction d w) a b) x.val)
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_smul (infinitesimalAction d w) c a) x.val)

theorem finiteAction_apply (a : S.space.g) (x : FinitePart S π) :
    (finiteAction d w h a x).val = infinitesimalAction d w a x.val := rfl

theorem finiteAction_bracket (a b : S.space.g) :
    finiteAction d w h (bracket a b) =
      finiteAction d w h a * finiteAction d w h b - finiteAction d w h b * finiteAction d w h a := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun (infinitesimal_bracket d w a b) x.val)

theorem finiteAction_direction (u : Coordinate S.V) (x : FinitePart S π) :
    (finiteAction d w h (HC.direction S.space u) x).val = (derivative d w).act u x.val := by
  rw [finiteAction_apply,infinitesimal_direction]

end BMSZ.AC
