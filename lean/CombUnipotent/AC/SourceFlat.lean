import CombUnipotent.AC.SourceSubstitution
import CombUnipotent.AC.PrincipalFlat
import Mathlib.RingTheory.Polynomial.Basic

/-! # Flatness at a joint point for regular descent of excess at most one -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Orbit Orbit.Levi ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

namespace Model

variable {xs : DualPart} {z : ι → ℂ}

include Z in
theorem source_lift (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : P.momentLeft Q (β z) ∈ shape P xs)
    (hy : P.momentRight Q (β z) ∈ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))
    (he : finrank ℂ V - xs.tail.sum ≤ 1) (x : Q.p) :
    ∃ v : ι → ℂ, derivative P Q (β z) (β v) = x.val := by
  obtain ⟨c,hc,e⟩ :=
    (SourceMoment.small_excess Z.chart.dual h hx hy he).2 (Z.chart.polarized z) x.val x.prop
  rw [← Z.onto] at hc
  obtain ⟨v,rfl⟩ := hc
  exact ⟨v,e⟩

include Z in
theorem source_dual [DecidableEq δ] (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : P.momentLeft Q (β z) ∈ shape P xs)
    (hy : P.momentRight Q (β z) ∈ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))
    (he : finrank ℂ V - xs.tail.sum ≤ 1) :
    ∃ D : δ → Derivation ℂ (Pol ι) (Pol ι), ∀ i j,
      eval z (D j (d.substitution ι (MvPolynomial.X i))) = if i = j then 1 else 0 := by
  choose v hv using fun j ↦ Z.source_lift h hx hy he (d.basis j)
  refine ⟨fun j ↦ mkDerivation ℂ (fun i ↦ C (v j i)),?_⟩
  intro i j
  rw [Affine.Frame.substitution,aeval_X,Z.source_derivative,hv,linear_apply,
    Basis.equivFun_apply,Basis.repr_self_apply]
  simp only [eq_comm]

include Z in
/-- Only the differential on the chosen slice variables matters. A polynomial
taking value one defines the required neighborhood, even in rank zero. -/
theorem source_flat_at (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : P.momentLeft Q (β z) ∈ shape P xs)
    (hy : P.momentRight Q (β z) ∈ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))
    (he : finrank ℂ V - xs.tail.sum ≤ 1) :
    let := (d.substitution ι).toAlgebra
    ∃ g : Pol ι, eval z g = 1 ∧
      Module.Flat (MvPolynomial δ ℂ) (Localization.Away g) := by
  let := (d.substitution ι).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
  obtain ⟨D,hD⟩ := Z.source_dual d h hx hy he
  exact Submersion.neighbourhood (MvPolynomial.X : δ → MvPolynomial δ ℂ) D
    MvPolynomial.adjoin_range_X (MvPolynomial.aeval z) hD

end Model

end BMSZ.AC
