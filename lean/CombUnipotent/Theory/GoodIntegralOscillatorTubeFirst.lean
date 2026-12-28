import CombUnipotent.Theory.GoodIntegralOscillatorTubeVelocity

/-! # From pointwise derivatives to the span of first derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open Fischer.Motion
namespace Picture
variable (D : Picture B n)
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable (hψ : u.frame.native.Natural ψ)
include hψ

theorem hit {b : Bool} {i : Fin n} {c : ℂ} (g : D.Arc i (star b c))
    (a : ℤ) (p : Polynomials n) :
    ∃ w ∈ SiegelBarrier.first L (ℂ ∙ D.embed b a p), ∀ x,
      B.compact w x = star b (Quat.det R x) ^ (-a - (n:ℤ)) *
        velocity a i (reflected b (D.Z x)) (negative i) c p := by
  obtain ⟨d⟩ := Directional.native_multiplication u
  obtain ⟨w,hw⟩ := Directional.induced_first B d hψ.continuous _ g.direction (D.embed b a p)
  refine ⟨w,Submodule.subset_span ⟨_,Submodule.mem_span_singleton_self _,g.path,
    g.direction.zero,g.direction.cont,hw⟩,fun x ↦ ?_⟩
  exact (hw ((ContinuousMap.evalCLM ℂ x).comp B.compact)).unique (D.point g a p x)

def Arcs : Prop := ∀ i c, Nonempty (D.Arc i c)

theorem graph_boosts (h : D.Arcs) : D.Boosts := by
  intro b a i p hp
  obtain ⟨v,hv,ev⟩ := D.hit hψ (b := b) (c := 1) (h i _).some a p
  obtain ⟨w,hw,ew⟩ := D.hit hψ (b := b) (c := I) (h i _).some a p
  have he : v + -I • w = (2:ℂ) • D.embed b a (Casimir.direction a i p) := by
    apply B.inj
    apply ContinuousMap.ext
    intro x
    have e := Variation.extract (negative i) i a (D.skew_orientation b x) hp
    rw [map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,smul_eq_mul,
      smul_eq_mul,ev,ew,D.evaluate]
    rw [mul_left_comm (-I),← mul_add,e]
    exact mul_left_comm _ _ _
  have hvw := Submodule.add_mem _ hv (Submodule.smul_mem _ (-I) hw)
  rw [he] at hvw
  exact (Submodule.smul_mem_iff _ (two_ne_zero : (2:ℂ) ≠ 0)).mp hvw

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
