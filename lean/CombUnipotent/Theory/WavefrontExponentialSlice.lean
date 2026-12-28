import CombUnipotent.Theory.WavefrontExponentialHalf

/-! # A single exponential fibre of the normalized constant term -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace ExponentialFibre

attribute [local instance] CharacterSpace.Parabolic.measK CharacterSpace.Parabolic.measN

variable {L G : Type} [Group L] [Group G] {p : CharacterSpace.Parabolic L G}
    {A : Tests C p.source} {B : Tests C p.target}
    {κ : p.K → C.compactGroup} {dR : Measure (realRadical C P)}
    {ψ : Chart V → ℂ} {l : L}

def element (p : CharacterSpace.Parabolic L G) (l : L) (k : p.K) (n : p.N) :=
  k.val⁻¹ * p.embed l * n.val * k.val

/-- On one active Levi fibre, identify the nilpotent variable and the two
exponential densities. All hypotheses are pointwise or concern the Haar
measure on the unipotent group. -/
structure Slice (p : CharacterSpace.Parabolic L G) (A : Tests C p.source)
    (B : Tests C p.target) (κ : p.K → C.compactGroup)
    (dR : Measure (realRadical C P)) (ψ : Chart V → ℂ) (l : L) where
  u : p.N → realRadical C P
  r : ℝ≥0
  a : ℝ
  b : ℝ
  positive : 0 < r
  nonneg : 0 ≤ a
  measurable : Measurable u
  measure : p.dn.map u = r • dR
  factor : b = p.modulus l * a * (r : ℝ)^2
  amplitude : ∀ k n, B.amp (element p l k n) =
    density b * ψ (argument (A.log l) (κ k,u n))
  log : ∀ k n, B.amp (element p l k n) ≠ 0 →
    B.log (element p l k n) = argument (A.log l) (κ k,u n)

namespace Slice

variable (q : Slice p A B κ dR ψ l) (F : Chart V → ℂ)

theorem integrand (k : p.K) (n : p.N) :
    B.amp (element p l k n) * F (B.log (element p l k n)) =
      density q.b * (ψ (argument (A.log l) (κ k,q.u n)) *
        F (argument (A.log l) (κ k,q.u n))) := by
  rw [← mul_assoc, ← q.amplitude]
  by_cases h : B.amp (element p l k n) = 0
  · simp only [h,zero_mul]
  rw [q.log k n h]

theorem inner (hψ : Continuous ψ) (hF : Continuous F) (k : p.K) :
    (∫ n, B.amp (element p l k n) * F (B.log (element p l k n)) ∂p.dn) =
      (density q.b * (q.r : ℂ)) * ∫ y, ψ (argument (A.log l) (κ k,y)) *
        F (argument (A.log l) (κ k,y)) ∂dR := by
  simp_rw [q.integrand F]
  exact radical dR (A.log l) (κ k) q.u q.r (density q.b)
    q.measurable q.measure (ψ * F) (hψ.mul hF)

theorem jacobian [dR.IsAddHaarMeasure] (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) (hF : Continuous F)
    (hk : MeasurePreserving κ p.dk (compactHaar C)) :
    (Real.sqrt (p.modulus l) : ℂ) *
      (∫ k, ∫ n, B.amp (element p l k n) * F (B.log (element p l k n)) ∂p.dn ∂p.dk) =
      density q.a * ∫ v, ψ (act (A.log l) v) *
        F (act (A.log l) v) ∂verticalMeasure (compactHaar C) dR := by
  simp_rw [q.inner F hψ hF]
  have ht := compact_const κ hk dR (A.log l) (f := ψ * F)
    (hψ.mul hF) hs.mul_right (density q.b * (q.r : ℂ))
  simp only [Pi.mul_apply] at ht
  rw [ht, ← mul_assoc, half_density (p.positive l) q.nonneg q.positive q.factor]

end Slice

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
