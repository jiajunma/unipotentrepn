import CombUnipotent.Howe.RestrictedKernel
import CombUnipotent.AC.CentralCone
import CombUnipotent.AC.NilpotentAdmissible

/-!
# Biduality for algebraic modules with finite compact multiplicities

A functional in the restricted bidual factors through restriction
to a finite-dimensional test. Ordinary finite-dimensional biduality
on this test represents it by a vector of the original module.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [FiniteDimensional ℂ V] (M : HC s X) (hs : ClassicalCover s)

include hs in
theorem finiteTypes_of_length (h : M.FiniteLength) : FiniteTypes M.K := by
  obtain ⟨F,hF,ha⟩ := M.exists_good h
  exact finiteTypes_of_nil hF ha (PowerTraces.nilpotent_symbols s hs X M h F hF ha)

theorem restricted_bidual (hm : FiniteTypes M.K) : Function.Bijective (M.toBidual hs) := by
  refine ⟨fun _ _ e ↦ M.evaluation_injective hs (congrArg Subtype.val e),fun f ↦ ?_⟩
  obtain ⟨S,_,hS⟩ := M.bidual_test hs hm f
  let r := S.subtype.dualMap.comp M.restricted.subtype
  have h : f.val ∈ LinearMap.range r.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro l hl
    exact hS l (fun x hx ↦ DFunLike.congr_fun (LinearMap.mem_ker.mp hl) (⟨x,hx⟩ : S))
  obtain ⟨g,hg⟩ := h
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ S).surjective g
  exact ⟨x.val,Subtype.ext hg⟩

def bidualEquiv (hm : FiniteTypes M.K) :
    X ≃ₗ[ℂ] (M.restrictedDual hs).restricted :=
  LinearEquiv.ofBijective _ (M.restricted_bidual hs hm)

theorem bidualEquiv_apply (hm : FiniteTypes M.K) (x : X) (l : M.restricted) :
    (M.bidualEquiv hs hm x).val l = l.val x := rfl

theorem bidualEquiv_laws (hm : FiniteTypes M.K) :
    M.Respects ((M.restrictedDual hs).restrictedDual hs) (M.bidualEquiv hs hm).toLinearMap :=
  M.toBidual_laws hs

end BMSZ.AC.HC
