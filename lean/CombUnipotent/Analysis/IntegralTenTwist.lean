import CombUnipotent.Analysis.IntegralTenJoint
import CombUnipotent.Analysis.IntegralTenDirections
import CombUnipotent.Analysis.StarCompactTwist

/-! # Character twists preserve Howe uniqueness and the Lie action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
open Symplectic
variable [TopologicalSpace G] [ContinuousSMul ℂ X] (γ : UnitaryCharacter G)

theorem twist_unitary (h : UnitaryForm (fun g ↦ t g) B) :
    UnitaryForm (fun g ↦ γ.twist t g) B := by
  refine ⟨h.continuous,h.hermitian,h.positive,?_⟩
  intro g x y
  change B (γ.val g • t g x) (γ.val g • t g y) = B x y
  have he : conj (γ.val g) * γ.val g = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,γ.unit]
    simp
  rw [map_smulₛₗ B,LinearMap.smul_apply,map_smul,smul_smul,h.invariant,he,one_smul]

def untwist : Invariant (γ.twist t) ≃o Invariant t where
  toFun S := ⟨S.val,S.prop.1,by
    intro g x hx
    have he : γ.val g⁻¹ • (γ.twist t g x) = t g x := by
      change γ.val g⁻¹ • γ.val g • t g x = _
      rw [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
    exact he ▸ S.val.smul_mem (γ.val g⁻¹) (S.prop.2 g x hx)⟩
  invFun S := ⟨S.val,S.prop.1,fun g x hx ↦ S.val.smul_mem _ (S.prop.2 g x hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem Howe.twist (h : Howe t) : Howe (γ.twist t) := by
  let e := untwist (t := t) γ
  have tr (S : Invariant (γ.twist t)) (hs : MaximalIn (whole (γ.twist t)) S) :
      MaximalIn (whole t) (e S) := by
    refine ⟨hs.1,fun U hu hu' ↦ ?_⟩
    exact congrArg e (hs.2 (e.symm U) hu hu')
  intro S T hs ht
  exact e.injective (h _ _ (tr S hs) (tr T ht))

variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}
variable {D : Directions G R}

/-- For a quadratic character every point on a one-parameter subgroup
has trivial image, by evaluation at half the time. -/
theorem Compatible.twist (h : Compatible D t d)
    (hγ : ∀ g, γ.val g * γ.val g = 1)
    (hD : ∀ r u v, D.curve r (u + v) = D.curve r u * D.curve r v) :
    Compatible D (γ.twist t) d := by
  have he (r) (u : ℝ) : γ.twist t (D.curve r u) = t (D.curve r u) := by
    have hi : γ.val (D.curve r u) = 1 := by
      conv_lhs => rw [← add_halves u,hD,map_mul]
      exact hγ _
    change γ.val (D.curve r u) • t (D.curve r u) = _
    rw [hi,one_smul]
  intro r x L
  simp only [he]
  exact h r x L

end InductionStep

end BMSZ.Analysis.SectionTen
