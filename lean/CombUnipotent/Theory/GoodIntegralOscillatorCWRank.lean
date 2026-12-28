import CombUnipotent.Theory.GoodIntegralOscillatorCWDense
import CombUnipotent.Theory.SiegelFourierRallis

/-! # Fullness suffices for globalization of the compact-finite comparison at rank one -/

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

namespace CW

open SiegelRankOne

variable (Q : SiegelProblem)

/-- Infinitesimal data and extension of compact-finite intertwiners.
Closed range and compact-finite detection have separate proofs. -/
structure RankOne where
  source : ∀ i, SiegelRankOne.Compact Q.R (Q.family.action i)
  target : SiegelRankOne.Compact Q.R (SiegelRankOne.principal Q).τ
  stable : ∀ i, (source i).Realizes
  full : ∀ f : (∀ i, (source i).V) →ₗ[ℂ] target.V,
    SiegelRankOne.Algebra.Intertwines (fun i ↦ (source i).alg) target.alg f →
    ∃ F : (∀ i, Q.family.space i) →L[ℂ] (SiegelRankOne.principal Q).X,
      SiegelRankOne.Equivariant Q.family.action (SiegelRankOne.principal Q).τ F ∧
        ∀ v, F (SiegelRankOne.embed source v) = (f v).val

namespace RankOne

variable {Q} (u : RankOne Q) (h : ClosedRange)

theorem upper_finite (Q : SiegelProblem) (S : Submodule ℂ (∀ i, Q.family.space i))
    (hc : IsClosed (S : Set (∀ i, Q.family.space i)))
    (hs : ∀ g x, x ∈ S → piAct Q.family.action g x ∈ S) (hn : S ≠ ⊥) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ i, FiniteOrbit Q.R.native.K.subtype (Q.family.action i) (x i) := by
  obtain ⟨x,hx,he,hf⟩ := (upper_module Q.family).nonzero S hc hs hn
  refine ⟨x,hx,he,fun i ↦ ?_⟩
  exact FiniteOrbit.map (i := Q.R.native.K.subtype)
    (σ := upperAction Q.family)
    (ρ := (Q.family.χ i).twist (residual (Q.family.d i).ambient))
    (ContinuousLinearMap.proj (φ := Q.family.space) (R := ℂ) i)
    (fun _ _ ↦ rfl) hf

include h in
theorem globalization : SiegelRankOne.Globalization u.source u.target where
  full := u.full
  closed f he := h (upper_module Q.family) (factor_module Q.factors) f he
  finite := upper_finite Q

def hc : SiegelFourier.HC Q := ⟨u.source,u.target,u.stable,u.globalization h⟩

include u h in
theorem rallis (hs : Q.s = .Cstar) (hk : Q.xs.sum = 2) : Q.Rallis :=
  (u.hc h).rallis hs hk

end RankOne
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
