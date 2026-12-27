import CombUnipotent.Analysis.PrincipalLift
import CombUnipotent.Analysis.OscillatorComplex

/-!
# The boundary exponent is attained

The compact supremum norms for the principal series and the Schrödinger
normal form give the positive half of the assertion at the same quotient.
-/

noncomputable section
namespace BMSZ.Analysis.Principal
open MeasureTheory Real

variable {G H K : Type*} [MeasurableSpace H] [MeasurableSpace K]
  {dh : Measure H} {dk : Measure K} [IsProbabilityMeasure dk] {B : ℝ}
  (P : Projection dk) (S : Cartan (n := 1) dh (source.jacobian B))

def source_density (hB : 0 < B) :
    Density (n := 1) (2/2) 4 3 (source.jacobian B) := by
  change Density (n := source.rank) (2/2) 4 3 (source.jacobian B)
  rw [show (2 : ℝ)/2 = source.kind.alpha by rfl,
    show (4 : ℝ) = source.kind.beta by norm_num [source,Kind.beta,Kind.mult],
    show (3 : ℝ) = source.kind.nu source.dim by
      norm_num [source,Kind.nu,RootDensity.Signature.dim]]
  exact source.density hB

def Projection.input (hB : 0 < B) (h : HC (2/2) 4 3 P.xi) :
    Input 2 4 3 (-2) P.xi (source.jacobian B) P.phi :=
  ⟨by norm_num,h,source_density hB,fun r ↦ (exp_pos _).le.trans (P.lower r),P.bounded h⟩

theorem Projection.measurable_phi (hm : Measurable (Function.uncurry P.height)) :
    Measurable P.phi := by
  have hw : Measurable (Function.uncurry P.weight) :=
    (measurable_const.mul hm).exp.mul (measurable_const.mul hm).exp
  exact (StronglyMeasurable.integral_prod_right (ν := dk) (f := P.weight)
    hw.stronglyMeasurable).measurable

variable {E F U V : Type*}
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup U] [AddCommGroup V]
  [Module ℂ E] [Module ℂ F] [Module ℂ U] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]
  {A : H → Pairing E U} {W : H → Pairing F V}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dh A W p q C)

/-- Ordinary convergence at the exponent minus two, using the compact model
and the full two-variable oscillator normal form in twenty-four coordinates. -/
theorem attained (hB : 0 < B) (hm : Measurable (Function.uncurry P.height))
    (hs : HC (2/2) 4 3 P.xi) {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    {p₁ : Seminorm ℂ E} {q₁ : Seminorm ℂ U} (hp : Continuous p₁) (hq : Continuous q₁)
    (hA : ∀ h x u, ∃ f g : K → ℂ, (∀ k, ‖f k‖ ≤ p₁ x) ∧ (∀ k, ‖g k‖ ≤ q₁ u) ∧
      A h x u = ∫ k, (P.weight (S.coord h) k : ℂ) * f k * g k ∂dk)
    (T : G → Coord 2) (σ : G → F →L[ℂ] F) (τ : G → V →L[ℂ] V)
    (hσ : ∀ g h y v, W h (σ g y) v = W h y (τ g v))
    {J : Type*} [TopologicalSpace J] [CompactSpace J]
    (D : J → Model 24 →ₗ[ℝ] Model 24)
    (hD : Continuous fun p : Model 24 × J ↦ D p.2 p.1)
    (u : F →L[ℝ] Model 24) (v : V →L[ℝ] Model 24)
    (hW : ∀ g h y w, InModel D (u y) (v w) 2 8 6 (T g) (S.coord h) (W h (σ g y) w)) :
    Nonempty (ReducedBound I.form
      (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (σ g)) T 2 (-2) Ξ) := by
  obtain ⟨p₂,q₂,hp₂,hq₂,hh⟩ := oscillator_coeffBound D hD u v
  let W' (a : G × H) := (W a.2).comp (σ a.1).toLinearMap
  have hω := hh (c := 2) (N := 8) (N' := 6) W' (fun a ↦ T a.1) (fun a ↦ S.coord a.2)
    (fun a ↦ hW a.1 a.2)
  rw [show (-2:ℝ) = 6 - 7 - loss 4 3 by norm_num [loss]]
  refine I.proposition_6_12 (q := p₂) (s := q₂) (N := 8) (P.input hB hs) hc S
    (P.measurable_phi hm) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp hp₂ hq hq₂ (P.compact_bound hA) σ τ T hσ ?_ ?_
  · intro g h y w
    have hb := hω (g,h) y w
    rw [show (2:ℝ)^2 = 4 by norm_num] at hb
    exact hb
  · intro x y z w
    have hi := I.absolute (pureTensor x y) (pureTensor z w)
    simp only [I.pure] at hi
    exact hi.aestronglyMeasurable

end BMSZ.Analysis.Principal
