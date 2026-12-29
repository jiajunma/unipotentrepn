import CombUnipotent.Howe.VacuumEquivalence
import CombUnipotent.Howe.SheetSubspaces

/-!
# Extending a compact action to the two algebraic sheets

The rational extension, if it exists, is uniquely determined by
the restriction to the inverse image of the real compact group.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
def transferAction (e : X ≃ₗ[ℂ] Y) (r : G →* Module.End ℂ X) :
    G →* Module.End ℂ Y where
  toFun g := e.toLinearMap.comp ((r g).comp e.symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro y
    change e (r 1 (e.symm y)) = y
    rw [map_one,Module.End.one_apply,e.apply_symm_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro y
    change e (r (g*h) (e.symm y)) = e (r g (e.symm (e (r h (e.symm y)))))
    rw [e.symm_apply_apply,map_mul]
    rfl

theorem transfer_apply (e : X ≃ₗ[ℂ] Y) (r : G →* Module.End ℂ X) (g : G) (x : X) :
    transferAction e r g (e x) = e (r g x) :=
  congrArg (fun z ↦ e (r g z)) (e.symm_apply_apply x)

theorem Rational.transfer {r : G →* Module.End ℂ X} (h : Rational s r) (e : X ≃ₗ[ℂ] Y) :
    Rational s (transferAction e r) := by
  intro y
  obtain ⟨A,B,hA,hB,he⟩ := h (e.symm y)
  refine ⟨_,_,hA.post e.toLinearMap,hB.post e.toLinearMap,fun g ↦ ?_⟩
  change s.vacuum g • e (r g (e.symm y)) = _
  rw [← map_smul,he,map_add,map_smul]
  rfl

variable [FiniteDimensional ℂ V]

theorem extension_unique {r : G →* Module.End ℂ X} {t : G →* Module.End ℂ Y}
    (hs : Sheet s) (hr : Rational s r) (ht : Rational s t) (e : X ≃ₗ[ℂ] Y)
    (h : ∀ k : s.realCompact, ∀ x, e (r k.val x) = t k.val (e x)) :
    transferAction e r = t := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (transfer_apply e r g x).trans (hr.intertwines ht hs e.toLinearMap h g x)

end BMSZ.AC
