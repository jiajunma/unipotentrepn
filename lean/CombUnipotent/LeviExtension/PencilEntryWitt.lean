import CombUnipotent.LeviExtension.PencilEntryVanishing
import CombUnipotent.LeviExtension.IncidencePathTransport
import CombUnipotent.LeviExtension.IncidencePathValue
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # Conjugated pencil entries vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {G : Type} [Group G] (s : Cover G Q) {H : Subgroup G}
    {y : Module.End ℂ (middle Q E)}
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (T : Module.End ℂ V)
open Effective

/-- Conjugated pencil entries vanish. -/
theorem pencil_entry_witt
    (ht : T ∈ Q.p)
    (hl : H ≤ levi s E)
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (hy : y ∈ hE.adapted.space.p)
    (hx : HasColumns y xs)
    (F : MvPolynomial ι ℂ)
    (hF : ∀ z ∈ incidence_image Q T xs (finrank ℂ E),
      T + z.1.val ∈ Q.p → MvPolynomial.aeval (b z) F = 0)
    (p : MvPolynomial (Option (Dual ℂ (Module.End ℂ V))) ℂ)
    (hp : matrixChartPresentation Q.g b p = F) :
    ∀ (g : G) (h : H) (a : ℂ),
      MvPolynomial.aeval
        (fun i : Option (Dual ℂ (Module.End ℂ V)) ↦
          (i.getD (0 : Dual ℂ (Module.End ℂ V)))
              ((s.rep g).conj
                (a • grading hE + middleLift hE ((r h).conj y))) +
            (-((i.getD (0 : Dual ℂ (Module.End ℂ V))) T) +
              a * matrixChartEntry Q.g i (0, 1)))
        p = 0 := by
  intro g h a
  exact pencil_entry_vanishing (E := E) (xs := xs) b T ht F hF p hp
    ((s.rep g).conj (a • grading hE + middleLift hE ((r h).conj y))) a
    (E.map (s.rep g).toLinearMap)
    (incidence_path_value hE s r hl hr hy h a g)
    (incidence_path_transport hE s r hl hr hy hx h a g)

end BMSZ.Theory.LeviExtension.CompactBase
