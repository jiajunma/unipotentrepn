import CombUnipotent.Cartans.RealParameterRootRestriction

/-! # Specializing continuation to one regular block -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.System
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {L V G : Type} [AddCommGroup L] [AddCommGroup V] [Module ℂ V] [Group G]
  {Y : System L V} {A : Coset G L} (D : Y.Invariant A) (ν : L)
  (hν : Function.Bijective (Y.evaluation ν))

def evaluationIso : Y.space ≃ₗ[ℂ] Y.block ν := LinearEquiv.ofBijective _ hν

def atBlock : Representation ℂ G (Y.block ν) :=
  ((evaluationIso ν hν).conjAlgEquiv ℂ).toMonoidHom.comp (continuation D)

theorem atBlock_value (g : G) (v : Y.block ν) :
    (atBlock D ν hν g v).val =
      ((evaluationIso ν hν).symm v).val (A.act g⁻¹ ν) := rfl

def evaluationEquiv : Representation.Equiv (continuation D) (atBlock D ν hν) :=
  Representation.Equiv.mk (evaluationIso ν hν) fun g ↦ by
    apply LinearMap.ext
    intro F
    change evaluationIso ν hν (continuation D g F) =
      evaluationIso ν hν (continuation D g ((evaluationIso ν hν).symm (evaluationIso ν hν F)))
    rw [LinearEquiv.symm_apply_apply]

end BMSZ.Counting.RealTorus.Coherent.System
