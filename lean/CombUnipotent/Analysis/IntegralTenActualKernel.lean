import CombUnipotent.Analysis.IntegralTenActualMeasurements

/-! # The literal twisted kernel in (7.8) and the values of both iterated integrals -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)

/-- The coefficient on the source is twisted before the first lift. -/
def kernel (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V)
    (x : E) (y : Model l) (w : Model m) (u : V) (v : Model l) (z : Model m)
    (r : S.G × A.G) : ℂ :=
  coefficients (γ.twist π) J r.2 x u * d.first.coeff r y v * d.second.coeff (1,r.1) w z

variable (Z : d.Integrals γ π J μ)
  (x : E) (y : Model l) (w : Model m) (u : V) (v : Model l) (z : Model m)

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E]
  [FirstCountableTopology E]

include Z in
theorem absolute :
    Integrable (d.kernel γ π J x y w u v z) (S.dg.prod A.dg) :=
  Z.Ω.integrable x y w u v z

theorem kernel_formula :
    Z.Ω.form (triple x y w) (triple u v z) =
      ∫ r, d.kernel γ π J x y w u v z r ∂S.dg.prod A.dg :=
  Z.Ω.formula x y w u v z

include Z in
theorem orders :
    (∫ h, ∫ g, d.kernel γ π J x y w u v z (h,g) ∂A.dg ∂S.dg) =
      ∫ g, ∫ h, d.kernel γ π J x y w u v z (h,g) ∂S.dg ∂A.dg := by
  have := S.σfinite
  have := A.σfinite
  have h := d.absolute γ Z x y w u v z
  exact (integral_prod _ h).symm.trans (integral_prod_symm _ h)

theorem same_integrand (Z' : d.Integrals γ π J μ) (r : S.G × A.G) :
    Z.Ω.integrand r = Z'.Ω.integrand r := by
  apply LinearMap.ext
  intro a
  exact LinearMap.ext (triple_ext _ _ (Z.Ω.cont r) (Z'.Ω.cont r)
    (fun x y j u v z ↦ (Z.Ω.pure r.1 r.2 x y j u v z).trans
      (Z'.Ω.pure r.1 r.2 x y j u v z).symm) a)

include Z in
theorem slices :
    (∀ h : S.G, Integrable (fun g ↦ d.kernel γ π J x y w u v z (h,g)) A.dg) ∧
    (∀ g : A.G, Integrable (fun h ↦ d.kernel γ π J x y w u v z (h,g)) S.dg) := by
  constructor
  · intro h
    exact ((Z.I.source.step h).integrable x y u v).mul_const (d.second.coeff (1,h) w z)
  · intro g
    simp only [kernel,mul_assoc]
    exact ((Z.I.target.step g).integrable y w v z).const_mul (coefficients (γ.twist π) J g x u)

theorem left_value :
    Z.I.left.form (pureTensor (Z.I.source.proj 1 (pureTensor x y)) w)
      (pureTensor (Z.I.source.projDual 1 (pureTensor u v)) z) =
      ∫ r, d.kernel γ π J x y w u v z r ∂S.dg.prod A.dg := by
  have := S.σfinite
  have := A.σfinite
  exact (Z.I.left_formula x y w u v z).trans (integral_prod _
    (d.absolute γ Z x y w u v z)).symm

theorem right_value :
    Z.I.right.form (pureTensor x (Z.I.target.proj 1 (pureTensor y w)))
      (pureTensor u (Z.I.target.projDual 1 (pureTensor v z))) =
      ∫ r, d.kernel γ π J x y w u v z r ∂S.dg.prod A.dg := by
  have := S.σfinite
  have := A.σfinite
  exact (Z.I.right_formula x y w u v z).trans (integral_prod_symm _
    (d.absolute γ Z x y w u v z)).symm

theorem same_form (Z' : d.Integrals γ π J μ) : Z.Ω.form = Z'.Ω.form := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k ↦
    congrArg (fun Q : Pairing (Triple E (Model l) (Model m)) (Triple V (Model l) (Model m)) ↦
      Q a b) (d.same_integrand γ Z Z' k)

end ClassicalGroup.Diagram

end BMSZ.Analysis.SectionTen.InductionStep
