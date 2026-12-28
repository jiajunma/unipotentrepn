import CombUnipotent.Theory.GoodIntegralOscillatorLadderLift

/-! # Verification of all real source factorization hypotheses -/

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


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

theorem polar_decomposition (g : S.G) :
    ∃ c r : S.G, g = 1 * c * r ∧
      (rep S r⁻¹).val ∈ S.space.compactGroup ∧
      Nonempty (PositiveDiagonal (rep S c⁻¹) (Module.finrank ℂ S.V)) ∧
      S.space.inverter * rep S c⁻¹ * S.space.inverter⁻¹ = (rep S c⁻¹)⁻¹ := by
  obtain ⟨b,p,hb,he,_,hi,hp,_⟩ := S.space.polar_decomposition (rep S g⁻¹)
  have ho : Function.Surjective (rep S) := S.onto
  obtain ⟨x,hx⟩ := ho (p 1)
  refine ⟨x⁻¹,x*g,by simp,?_,?_,?_⟩
  · rwa [mul_inv_rev,map_mul,map_inv _ x,hx,he,mul_inv_cancel_right]
  · rw [inv_inv,hx]
    exact hp _
  rw [inv_inv,hx]
  exact hi _

include a

theorem factors (hp : S.CoverData) : RealFactors a := by
  intro g
  obtain ⟨c,r,hg,hr,⟨B⟩,hi⟩ := polar_decomposition g
  obtain ⟨E,t,ha⟩ := spectral (matrix a c) (source_self a B hi) (source_eigen a B hi)
  obtain ⟨z,hz,h0,hz'⟩ := lift hp B
  refine ⟨1,c,r,hg,fun v w ↦ by simp only [identity],source_compact a r hr,E,t,ha,
    z,hz,fun x ↦ by simp only [h0,identity],?_⟩
  exact Ladder.derivative (B := E) (a := t) (P := fun s ↦ matrix a (z s))
    fun s i ↦ transfer a B (ha.eigen i) (hz' s)

include h ph

theorem verified : Decomposes d k :=
  decompose a h ph (factors a ph.middle)

theorem strict (ha : Admissible R.dk R.native.K.subtype (residual d.ambient)) :
    UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) :=
  genuine_form a h ph ha (factors a ph.middle)

theorem irreducible (hh : FiniteHowe d.ambient) :
    Positive.Irreducible (trivialFull d.ambient) :=
  genuine_simple a h ph (factors a ph.middle) hh

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
