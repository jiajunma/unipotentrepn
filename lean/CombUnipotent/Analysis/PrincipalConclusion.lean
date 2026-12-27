import CombUnipotent.Analysis.PrincipalSharp
import CombUnipotent.Analysis.PrincipalPhase
import CombUnipotent.Analysis.PrincipalOrbit
import CombUnipotent.Analysis.PrincipalOpposite
import CombUnipotent.Analysis.LiftModel

/-!
# Ordinary convergence and failure of overconvergence in the same lift

The hypotheses consist of model descriptions of the two inputs and
the structural facts about Cartan coordinates and Harish-Chandra functions.
The matrix integral, the two quotient seminorms and the phase of the vacuum
do not enter as assumptions.
-/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory Real

variable {G H J E F U V : Type*} [Group G] [Group H]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup U] [AddCommGroup V]
  [Module ℂ E] [Module ℂ F] [Module ℂ U] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]

namespace Principal

variable {K : Type*} [MeasurableSpace H] [MeasurableSpace K]
  {dh : Measure H} {dk : Measure K} [IsProbabilityMeasure dk] {B : ℝ}
  (P : Projection dk) (S : Cartan (n := 1) dh (source.jacobian B))
  {A : H → Pairing E U} {W : G × H → Pairing F V}

/-- Under the indicated compact and oscillator models, the greatest exponent
of the first lift in Definition 6.5 is exactly minus two. -/
theorem sharp (hB : 0 < B) (hS : Measurable S.coord)
    (hm : Measurable (Function.uncurry P.height))
    (hs : HC (2/2) 4 3 P.xi) {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    {p₁ : Seminorm ℂ E} {q₁ : Seminorm ℂ U} (hp : Continuous p₁) (hq : Continuous q₁)
    (hA : ∀ h x u, ∃ f g : K → ℂ, (∀ k, ‖f k‖ ≤ p₁ x) ∧ (∀ k, ‖g k‖ ≤ q₁ u) ∧
      A h x u = ∫ k, (P.weight (S.coord h) k : ℂ) * f k * g k ∂dk)
    (ha : ∀ x u, Measurable fun h ↦ A h x u)
    (T : G → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
    (M : Move W 1)
    (D : OscillatorChart J 24 W 2 8 6 (T ∘ Prod.fst) (S.coord ∘ Prod.snd))
    (hw : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (x : E) (u : U) (y : F) (v : V)
    (hx : ∀ h, A h x u = (P.phi (S.coord h) : ℂ))
    (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 2
      (T a.1) (S.coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor E F)) (q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ)
      (I : MatrixIntegral dh A (fun h ↦ W (1,h)) p q C), 0 < C ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left g)) T 2 η Ξ)}
        (-2) := by
  let R : Controlled A (P.phi ∘ S.coord) :=
    ⟨p₁,q₁,hp,hq,fun h ↦ (exp_pos _).le.trans (P.lower _),P.compact_bound hA,ha⟩
  have h4 : (2:ℝ)^2 = 4 := by norm_num
  obtain ⟨p,q,C,I,hC,hI⟩ := OscillatorChart.first_lift (c := 2) (ν' := 3) (μ := -2)
    (ν := 7) (Ξ' := P.xi) (Ξ := Ξ) (by rw [h4]; exact P.input hB hs)
    (by rw [h4]; exact hc) S (P.measurable_phi hm) (by norm_num) R M D he hw
  refine ⟨p,q,C,I,hC,?_,?_⟩
  · rw [show (6:ℝ)-7-loss (2*2) (-2+8-3) = -2 by norm_num [loss]] at hI
    exact hI
  · intro η hη
    by_contra! hgt
    refine no_overconvergence P S I x u y v hx hB hS hc T M.left ?_ ⟨η,hgt,hη⟩
    intro t ht'
    obtain ⟨g,hg⟩ := ht t ht'
    refine ⟨g,hg,fun h ↦ ?_⟩
    rw [← M.first,← hg]
    exact hv.cartanValue (t := fun a ↦ T a.1) (r := fun a ↦ S.coord a.2) hW (g,h)

end Principal
end BMSZ.Analysis
