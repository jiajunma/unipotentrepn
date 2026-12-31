import CombUnipotent.LeviExtension.PencilEntryWitt
import CombUnipotent.LeviExtension.PencilEntryValue
import CombUnipotent.LeviExtension.AmbientPathEval
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.GeometricConjugation

/-! # Test every equation of the centred incidence in the Cartan slice on the geometric character of the actual conjugated Witt pencil -/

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
open BMSZ.AC
variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Test every equation of the centred incidence in the Cartan slice on the geometric character of the actual conjugated Witt pencil. -/
theorem pencil_path_equation
    (ht : T ∈ Q.p) (hl : H ≤ levi s E)
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (hy : y ∈ hE.adapted.space.p) (hx : HasColumns y xs)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) (ξ : leviRing s H →ₐ[ℂ] Ω) (c : Ω)
    (q : MvPolynomial ι ℂ →ₐ[ℂ] Ω)
    (hqt : q (matrixChartPolynomial b (matrixChartEntry Q.g none)) = c)
    (F : MvPolynomial ι ℂ)
    (hF : ∀ z ∈ incidence_image Q T xs (finrank ℂ E), T + z.1.val ∈ Q.p →
      MvPolynomial.aeval (b z) F = 0) :
    let y' := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] y)
    let Y := geometricConjugation s χ
      (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y')
    (∀ l : Dual ℂ (End ℂ V),
      q (matrixChartPolynomial b (matrixChartEntry Q.g (some l))) =
        read l (Y - ((1 : Ω) ⊗ₜ[ℂ] T))) → q F = 0 := by
  intro y' Y hY
  obtain ⟨p, hp⟩ := matrix_chart_surjective Q.g b F
  let P := matrixChartPresentation Q.g b
  let l : Option (Dual ℂ (End ℂ V)) → Dual ℂ (End ℂ V) :=
    fun i => i.getD (0 : Dual ℂ (End ℂ V))
  let d : Option (Dual ℂ (End ℂ V)) → ℂ := fun i => -(l i T)
  let e : Option (Dual ℂ (End ℂ V)) → ℂ :=
    fun i => matrixChartEntry Q.g i (0, 1)
  have hw := pencil_entry_witt hE s r b T ht hl hr hy hx F hF p hp
  have hmain : (q.comp P) p = 0 :=
    ambient_path_eval χ ξ
      (fun g : G => (s.rep g).conj.toLinearMap)
      (fun h : H => (r h).conj.toLinearMap)
      (middleLift hE) (grading hE) y l d e
      (geometric_conjugation_regular s)
      (levi_middle_regular hE hl r hr)
      p (by simpa [l, d, e] using hw)
      c (q.comp P)
      (by
        intro i
        exact pencil_entry_value Q.g b T Y c q hqt hY i)
  rw [← hp]
  exact hmain

end BMSZ.Theory.LeviExtension.CompactBase
