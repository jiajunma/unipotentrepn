import CombUnipotent.Analysis.IntegralTenActualStep
import CombUnipotent.Analysis.IntegralCycleFamilyChoice

/-! # Single and double integrals with the actual determinant factors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

variable (F : Family A U R s xs q)
open Moment.Cycle.Stabilizer.FamilyBounds
variable (k : Cases s xs) (x : E) (y : Model (F.l k)) (w : Model (F.m k))
  (u : V) (y' : Model (F.l k)) (w' : Model (F.m k))

def one_kernel (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V)
    (x : E) (y : Model (F.l k)) (u : V) (y' : Model (F.l k)) (h : (F.S k).G) (g : A.G) :=
  choice A k.val.2 g * J (π g x) u * (F.d k).first.coeff (h,g) y y'

def two_kernel (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V)
    (x : E) (y : Model (F.l k)) (w : Model (F.m k))
    (u : V) (y' : Model (F.l k)) (w' : Model (F.m k)) (r : (F.S k).G × A.G) :=
  F.one_kernel k π J x y u y' r.1 r.2 * (F.d k).second.coeff (1,r.1) w w'

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E]

omit [TopologicalSpace V] in
theorem coefficient_at (ht : AmbientTests F) (g : A.G) :
    coefficients ((F.γ k).twist π) J g x u = choice A k.val.2 g * J (π g x) u := by
  change J ((F.γ k).val g • π g x) u = _
  rw [character_at F k ht,map_smul,LinearMap.smul_apply,smul_eq_mul]

omit [TopologicalSpace V] in
theorem kernels_at (ht : AmbientTests F) :
    (F.d k).kernel (F.γ k) π J x y w u y' w' = F.two_kernel k π J x y w u y' w' := by
  funext r
  rw [Diagram.kernel,F.coefficient_at k x u ht]
  rfl

omit [TopologicalSpace V] in
theorem kernel_norm (ht : AmbientTests F) (r : (F.S k).G × A.G) :
    ‖F.two_kernel k π J x y w u y' w' r‖ =
      ‖J (π r.2 x) u‖ * ‖(F.d k).first.coeff r y y'‖ * ‖(F.d k).second.coeff (1,r.1) w w'‖ := by
  rw [← F.kernels_at k x y w u y' w' ht,Diagram.kernel,norm_mul,norm_mul]
  exact congrArg (fun z ↦ z * ‖(F.d k).first.coeff r y y'‖ *
    ‖(F.d k).second.coeff (1,r.1) w w'‖) ((F.γ k).norm_eq π J r.2 x u)

variable (Z : (F.d k).Integrals (F.γ k) π J μ)

theorem single_signed (ht : AmbientTests F) (h : (F.S k).G) :
    Integrable (F.one_kernel k π J x y u y' h) A.dg ∧
      (Z.I.source.step h).form (pureTensor x y) (pureTensor u y') =
        ∫ g, F.one_kernel k π J x y u y' h g ∂A.dg := by
  have he : F.one_kernel k π J x y u y' h =
      fun g ↦ coefficients ((F.γ k).twist π) J g x u * (F.d k).first.coeff (h,g) y y' := by
    funext g
    rw [F.coefficient_at k x u ht]
    rfl
  rw [he]
  exact ⟨(Z.I.source.step h).integrable x y u y',(Z.I.source.step h).formula x y u y'⟩

theorem double_signed (ht : AmbientTests F) :
    let K := F.two_kernel k π J x y w u y' w'
    Integrable K ((F.S k).dg.prod A.dg) ∧
    (∀ h, Integrable (fun g ↦ K (h,g)) A.dg) ∧
    (∀ g, Integrable (fun h ↦ K (h,g)) (F.S k).dg) ∧
    (∫ h, ∫ g, K (h,g) ∂A.dg ∂(F.S k).dg) =
      (∫ g, ∫ h, K (h,g) ∂(F.S k).dg ∂A.dg) ∧
    Z.Ω.form (triple x y w) (triple u y' w') =
      (∫ r, K r ∂(F.S k).dg.prod A.dg) ∧
    Z.I.left.form (pureTensor (Z.I.source.proj 1 (pureTensor x y)) w)
      (pureTensor (Z.I.source.projDual 1 (pureTensor u y')) w') =
      (∫ r, K r ∂(F.S k).dg.prod A.dg) ∧
    Z.I.right.form (pureTensor x (Z.I.target.proj 1 (pureTensor y w)))
      (pureTensor u (Z.I.target.projDual 1 (pureTensor y' w'))) =
      (∫ r, K r ∂(F.S k).dg.prod A.dg) := by
  rw [← F.kernels_at k x y w u y' w' ht]
  obtain ⟨h₁,h₂⟩ := (F.d k).slices (F.γ k) Z x y w u y' w'
  exact ⟨(F.d k).absolute (F.γ k) Z _ _ _ _ _ _,h₁,h₂,
    (F.d k).orders (F.γ k) Z _ _ _ _ _ _,(F.d k).kernel_formula (F.γ k) Z _ _ _ _ _ _,
    (F.d k).left_value (F.γ k) Z _ _ _ _ _ _,(F.d k).right_value (F.γ k) Z _ _ _ _ _ _⟩

end ClassicalGroup.Family

end BMSZ.Analysis.SectionTen.InductionStep
