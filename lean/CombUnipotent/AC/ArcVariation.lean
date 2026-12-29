import CombUnipotent.AC.FullArc
import CombUnipotent.AC.RationalSystem

/-! # The right logarithmic derivative along a rational isometry arc -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

namespace Arc

variable (A : Arc Q)

def localArc (a z : ℂ) : Q.isometryGroup := (A.r a)⁻¹ * A.r (a+z)

omit [FiniteDimensional ℂ V] in
theorem local_zero (a : ℂ) : A.localArc a 0 = 1 := by
  rw [localArc,add_zero,inv_mul_cancel]

/-- A tangent obtained by translating the arc back to the identity.
The simultaneous inverse derivative is needed for conjugation. -/
def Tangent (a : ℂ) (x : matrixLie Q) : Prop :=
  Variation (fun z ↦ (A.localArc a z).val.toLinearMap) x.val ∧
  Variation (fun z ↦ ((A.localArc a z)⁻¹).val.toLinearMap) (-x.val)

theorem tangent_exists (a : ℂ) (ha : A.domain ∈ 𝓝 a) : ∃ x, A.Tangent a x := by
  let Ω := {z : ℂ | a+z ∈ A.domain}
  have hΩ : Ω ∈ 𝓝 0 := by
    have h : Tendsto (fun z : ℂ ↦ a+z) (𝓝 0) (𝓝 a) := by
      simpa [ContinuousAt] using (show ContinuousAt (fun z : ℂ ↦ a+z) 0 by fun_prop)
    exact h ha
  have hf : RationalEnd Ω (fun z ↦ (A.localArc a z).val.toLinearMap) :=
    (RationalEnd.const _ ((A.r a)⁻¹).val.toLinearMap).mul (A.forward.shift a)
  have hb : RationalEnd Ω (fun z ↦ ((A.localArc a z)⁻¹).val.toLinearMap) := by
    simp only [localArc,mul_inv_rev,inv_inv]
    exact (A.backward.shift a).mul (RationalEnd.const _ (A.r a).val.toLinearMap)
  obtain ⟨p,hp⟩ := hf.variation hΩ
  obtain ⟨q,hq⟩ := hb.variation hΩ
  have he : q = -p := hp.inverse (by rw [A.local_zero];rfl) (fun z ↦ by
    change (A.localArc a z * (A.localArc a z)⁻¹).val.toLinearMap = _
    rw [mul_inv_cancel]; rfl) hq
  rw [he] at hq
  refine ⟨⟨p,?_⟩,hp,hq⟩
  intro v w
  have eq (z : ℂ) :
      Q.B ((A.localArc a z).val v) w = Q.B v (((A.localArc a z)⁻¹).val w) := by
    have t := (A.localArc a z).prop v ((A.localArc a z).val.symm w)
    rw [LinearEquiv.apply_symm_apply] at t
    exact t
  have h0 := hp v (Q.B.flip w)
  change HasDerivAt (fun z ↦ Q.B ((A.localArc a z).val v) w) (Q.B (p v) w) 0 at h0
  simp_rw [eq] at h0
  have e : Q.B (p v) w = Q.B v ((-p) w) := h0.unique (hq w (Q.B v))
  rw [e,LinearMap.neg_apply,map_neg,neg_add_cancel]

def velocity (a : ℂ) : matrixLie Q :=
  if ha : A.domain ∈ 𝓝 a then (A.tangent_exists a ha).choose else 0

theorem tangent {a : ℂ} (ha : A.domain ∈ 𝓝 a) : A.Tangent a (A.velocity a) := by
  rw [velocity,dite_eq_left ha]
  exact (A.tangent_exists a ha).choose_spec

end Arc

end BMSZ.AC.Isometry
