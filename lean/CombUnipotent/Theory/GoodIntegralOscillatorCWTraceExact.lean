import CombUnipotent.Theory.GoodIntegralOscillatorCWCyclic

/-! # Finite-rank trace on a short exact sequence of topological representations -/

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


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
namespace FiniteTrace
open LinearMap
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G]

variable {C : Theory.Action R.G} (s : UnitaryLift.ShortExact A B C)
include s

theorem splitting :
    ∃ (k : B.V →ₗ[ℂ] A.V) (j : C.V →ₗ[ℂ] B.V),
      (∀ x, s.i (k x) + j (s.q x) = x) ∧
      (∀ x, k (s.i x) = x) ∧ (∀ x, s.q (j x) = x) := by
  obtain ⟨j,hj⟩ := s.q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr s.onto)
  have e (x) : s.q (j x) = x := LinearMap.congr_fun hj _
  let d := LinearMap.id - j.comp s.q.toLinearMap
  have hd (x) : d x ∈ s.i.range := by
    rw [← s.exactness]
    change s.q (x - j (s.q x)) = 0
    rw [map_sub,e,sub_self]
  let u := LinearEquiv.ofInjective s.i.toLinearMap s.closed.injective
  let k := u.symm.toLinearMap.comp (d.codRestrict s.i.range hd)
  have h (x) : s.i (k x) = x - j (s.q x) :=
    congrArg Subtype.val (u.apply_symm_apply ⟨d x,hd x⟩)
  refine ⟨k,j,fun x ↦ ?_,fun x ↦ s.closed.injective ?_,e⟩
  · rw [h,sub_add_cancel]
  have hz : s.q (s.i x) = 0 := by
    change s.i x ∈ s.q.ker
    rw [s.exactness]
    exact ⟨x,rfl⟩
  rw [h,hz,map_zero,sub_zero]

theorem exact_trace (u : Module.End ℂ A.V) (v : Module.End ℂ B.V)
    (w : Module.End ℂ C.V) [FiniteDimensional ℂ v.range]
    (hi : ∀ x, s.i (u x) = v (s.i x)) (hq : ∀ x, s.q (v x) = w (s.q x)) :
    tr v = tr u + tr w := by
  obtain ⟨k,j,e,hk,hj⟩ := splitting s
  have h₁ : k.comp (v.comp s.i.toLinearMap) = u :=
    LinearMap.ext fun x ↦ (congrArg k (hi x).symm).trans (hk _)
  have h₂ : s.q.toLinearMap.comp (v.comp j) = w :=
    LinearMap.ext fun x ↦ (hq _).trans (congrArg w (hj x))
  rw [split_trace v s.i.toLinearMap s.q.toLinearMap k j e,h₁,h₂]

end FiniteTrace
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
