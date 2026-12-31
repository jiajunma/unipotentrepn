import CombUnipotent.LeviExtension.PencilPathEquation
import CombUnipotent.LeviExtension.PencilPathIdeal

/-! # Derive both the image ideal and Cartan generator equations for the series from the geometric Witt readings -/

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
variable {S : Type} [CommRing S] [Algebra ℂ S]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Derive both the image ideal and Cartan generator equations for the series from the geometric Witt readings. -/
theorem pencil_path_equations
    (ht : T ∈ Q.p) (hl : H ≤ levi s E)
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (hy : y ∈ hE.adapted.space.p) (hx : HasColumns y xs)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) (ξ : leviRing s H →ₐ[ℂ] Ω) (c : Ω)
    (u : S →ₐ[ℂ] Ω) (hu : Function.Injective u)
    (q : MvPolynomial ι ℂ →ₐ[ℂ] S)
    (hqt : u (q (matrixChartPolynomial b (matrixChartEntry Q.g none))) = c) :
    let y' := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] y)
    let Y := geometricConjugation s χ
      (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y')
    (∀ l : Dual ℂ (End ℂ V),
      u (q (matrixChartPolynomial b (matrixChartEntry Q.g (some l)))) =
        read l (Y - ((1 : Ω) ⊗ₜ[ℂ] T))) →
    image_equations T xs (finrank ℂ E) b ≤ RingHom.ker q.toRingHom ∧
      ∀ i, q (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0 := by
  intro y' Y hY
  apply pencil_path_ideal T xs (finrank ℂ E) b q u ht hu
  intro F hF
  exact pencil_path_equation hE s r b T ht hl hr hy hx χ ξ c (u.comp q) hqt F hF hY

end BMSZ.Theory.LeviExtension.CompactBase
