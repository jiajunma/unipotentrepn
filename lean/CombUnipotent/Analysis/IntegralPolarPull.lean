import CombUnipotent.Analysis.IntegralPolarPartner

/-! # Polynomial action conventions on the polarized space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit MvPolynomial
open scoped Classical TensorProduct


/-- Pointwise pullback by a linear map, twisted by a vacuum scalar. -/
def Pull {ι : Type*} (u : MvPolynomial ι ℂ → MvPolynomial ι ℂ)
    (q : Module.End ℂ (ι → ℂ)) (c : ℂ) : Prop :=
  ∀ (z : ι → ℂ) p, MvPolynomial.eval z (u p) = c * MvPolynomial.eval (q z) p

variable {G H ι V W : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]

structure PolynomialActions (s : Cover G Q) (t : Cover H P)
    (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ) (b : TargetMove (Poly V) (Poly W) H a) :
    Prop where
  source : ∀ g, ∃ q : Module.End ℂ (ι → ℂ),
    (∀ z, β (q z) = howeAction (1,s.rep g⁻¹) (β z)) ∧ Pull (a g) q (s.vacuum g)
  target : ∀ k, ∃ q : Module.End ℂ (ι → ℂ),
    (∀ z, β (q z) = howeAction (t.rep k⁻¹,1) (β z)) ∧ Pull (b.move k) q (t.vacuum k)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
