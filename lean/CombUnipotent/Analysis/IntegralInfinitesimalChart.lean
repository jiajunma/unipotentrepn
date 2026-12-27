import CombUnipotent.Analysis.IntegralInfinitesimalFibre
import CombUnipotent.Analysis.IntegralFibreRegular

/-! # Orbit representatives on the actual polarization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module BMSZ.Orbit MvPolynomial
open scoped Classical TensorProduct

universe u g w
variable {G H : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}


variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}

/-- Source space Q on V, target space P on W. -/
structure Polarized (P : ClassicalSpace W) (Q : ClassicalSpace V) (xs : DualPart)
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) : Prop where
  dual : P.IsHoweDual Q
  onto : LinearMap.range β = P.polarization Q
  injective : LinearMap.ker β = ⊥
  adj : ∀ z, α z = P.bilAdjoint Q (β z)
  regular : DualPart.RegularDescent xs (finrank ℂ V)
  target : xs.sum = finrank ℂ W
  source_map : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β
  target_map : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α

namespace Polarized

variable (c : Polarized P Q xs α β) {x : Module.End ℂ W}

abbrev input (Q : ClassicalSpace V) (xs : DualPart) :=
  rankIdeal (Q.p : Set (Module.End ℂ V)) (DualPart.momentDescent xs (finrank ℂ V))

abbrev output (P : ClassicalSpace W) (xs : DualPart) :=
  rankIdeal (P.p : Set (Module.End ℂ W)) xs

abbrev points (P : ClassicalSpace W) (Q : ClassicalSpace V) (xs : DualPart)
    (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) (x : Module.End ℂ W) :=
  Infinitesimal.jointFibre P Q β x xs

include c in
omit [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem above {z : ι → ℂ} (hz : z ∈ points P Q xs β x) :
    Above (aeval (R := ℂ) z).toLinearMap x (P.momentRight Q (β z)) := by
  have hh := at_joint c.source_map c.target_map z
  rw [c.adj,← ClassicalSpace.momentLeft,← ClassicalSpace.momentRight,hz.1] at hh
  exact hh

include c in
omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem no_point (hx : HasColumns x xs) (he : points P Q xs β x = ∅) :
    (input Q xs).map (algebraMap (Poly V) (MvPolynomial ι ℂ)) ⊔
      (point x).asIdeal.map (algebraMap (Poly W) (MvPolynomial ι ℂ)) = ⊤ := by
  rw [c.source_map,c.target_map]
  exact (Infinitesimal.joint_ideal c.dual c.onto c.injective c.adj c.regular hx).symm.trans
    (by change vanishingIdeal ℂ (points P Q xs β x) = _; rw [he,vanishingIdeal_empty])

include c in
omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem reduced_at (hx : HasColumns x xs) :
    ∃ d, ev x d ≠ 0 ∧ RadicalOff
      ((input Q xs).map (algebraMap (Poly V) (MvPolynomial ι ℂ)))
      (algebraMap (Poly W) (MvPolynomial ι ℂ) d) := by
  rw [c.source_map,c.target_map]
  exact Infinitesimal.proposition_8_10 c.dual c.onto c.injective c.adj c.regular hx

end Polarized

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
