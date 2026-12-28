import CombUnipotent.Theory.GoodIntegralTowerJoint

/-! # The ordinary and restricted Fubini identities on the product -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite

set_option maxHeartbeats 1100000
namespace Kernel

variable {S A : Stage} {n m : ℕ} {X : Smooth A}
    (T : Theta S X m) (y v : Model T.l) (L : Kernel A n) (h : S.G)

theorem read (i : Integrable ((L.next T y v).K h) (L.next T y v).space.μ) :
    (∫ a, (L.next T y v).K h a ∂(L.next T y v).space.μ) =
      ∫ g, row T y v h g * (∫ a, L.K g a ∂L.space.μ) ∂A.dg := by
  let f := fun z : A.G × L.space.H ↦ row T y v h z.1 * L.K z.1 z.2
  change Integrable f (A.dg.prod L.space.μ) at i
  change (∫ a, f a ∂A.dg.prod L.space.μ) = _
  rw [integral_prod _ i]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  exact integral_const_mul (row T y v h g) (L.K g)

theorem window (i : Integrable ((L.next T y v).K h) (L.next T y v).space.μ)
    (r : ℝ) (rs : List ℝ) :
    (∫ a in (L.next T y v).space.window (r :: rs),
      (L.next T y v).K h a ∂(L.next T y v).space.μ) =
    ∫ g in ball A r, row T y v h g * (∫ a in L.space.window rs, L.K g a ∂L.space.μ) ∂A.dg := by
  let f := fun z : A.G × L.space.H ↦ row T y v h z.1 * L.K z.1 z.2
  change Integrable f (A.dg.prod L.space.μ) at i
  change (∫ a in ball A r ×ˢ L.space.window rs, f a ∂A.dg.prod L.space.μ) = _
  rw [setIntegral_prod _ i.integrableOn]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  exact integral_const_mul (row T y v h g) (L.K g)

end Kernel

end BMSZ.Theory.GoodIntegral.TowerBounds
