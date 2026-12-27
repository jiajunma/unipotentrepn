import CombUnipotent.Analysis.IntegralFibreFormula

/-! # The reduced calculation for the regular two-moment data -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module BMSZ.Orbit

universe u
variable {G H : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

/- The preceding evaluation formula specializes to every actual joint point. -/
omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem at_joint (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α) (z : ι → ℂ) :
    Above (MvPolynomial.aeval (R := ℂ) z).toLinearMap
      ((α z).comp (β z)) ((β z).comp (α z)) := by
  constructor
  · intro p w
    rw [Algebra.smul_def,hα,AlgHom.toLinearMap_apply,map_mul,pullback_eval]
    rfl
  · intro p w
    rw [Algebra.smul_def,hβ,AlgHom.toLinearMap_apply,map_mul,pullback_eval]
    rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [AddCommGroup C] [PartialOrder C]
  {D : Associated.{u} (Poly V) G B} {E : Associated.{u} (Poly W) H C}
  {θ : B →+ C} {xs : DualPart} {S : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)}

theorem regular_reduced (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (hreg : DualPart.RegularDescent xs (finrank ℂ V)) (hdim : xs.sum = finrank ℂ W)
    (hT : ∀ z, (α z).comp (β z) ∈ T)
    (s : ∀ {F : Type u} [AddCommGroup F] [Module (Poly V) F]
      [Module ℂ F] [IsScalarTower ℂ (Poly V) F] (t : G → F →+ F),
      D.valid t → rankIdeal S (DualPart.momentDescent xs (finrank ℂ V)) ≤
        Module.annihilator (Poly V) F →
      Nonempty (AtOrbits D E θ b (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V)))
        (rankIdeal T xs) t)) :
    Reduced D E θ b (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V))) := by
  refine reduced (J := rankIdeal T xs) ?_ (Ideal.fg_of_isNoetherianRing _) s
  rw [hα,hβ]
  exact regular_radical α β S hreg hdim hT

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
