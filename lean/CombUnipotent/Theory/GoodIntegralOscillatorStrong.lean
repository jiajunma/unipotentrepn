import CombUnipotent.Theory.GoodIntegralOscillatorJoint

/-! # Strong continuity on the maximal compact subgroup -/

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

open Filter Topology

namespace Relation

open Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [BaireSpace X]


variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
  (π : K →* (X →L[ℂ] X))
  (ht : ∀ d, Direction d → ∀ x, Continuous fun t ↦ π (d t) x)

include ht in
theorem strong (C : Directional.CompactCoordinates K)
    (hw : Extension.Product {d | Direction d} C.u) (x : X) :
    Continuous fun k ↦ π k x := by
  have hw' := word π ht hw (fun _ ↦ x) continuous_const
  rw [continuous_iff_continuousAt]
  intro k
  have hk : Tendsto (fun a : K ↦ k⁻¹*a) (𝓝 k) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (inv_mul_cancel k)
  have he : ContinuousAt (fun a : K ↦ C.v (C.R (k⁻¹*a))) k := by
    have hv : ContinuousAt C.v (C.R (k⁻¹*k)) := by
      rw [inv_mul_cancel,map_one]
      exact C.retract.continuousAt
    exact hv.comp (f := fun a : K ↦ C.R (k⁻¹*a))
      (C.radial.comp (continuous_const.mul continuous_id)).continuousAt
  have hm := (π k).continuous.continuousAt.comp (hw'.continuousAt.comp he)
  apply hm.congr_of_eventuallyEq
  filter_upwards [hk.eventually C.near] with a ha
  change π a x = π k (π (C.u (C.v (C.R (k⁻¹*a)))) x)
  rw [ha]
  change _ = (π k * π (k⁻¹*a)) x
  rw [← map_mul,mul_inv_cancel_left]

open ClassicalGroup.Family Directional RootDensity

theorem principal {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections R}
    (S : ScalarSection u ψ L) (hψ : Continuous ψ) (x : L.X) :
    Continuous fun a ↦ L.τ (R.native.K.subtype a) x := by
  obtain ⟨C,hC⟩ := compact_exists (u := u)
  obtain ⟨m⟩ := native_multiplication u
  have hv := ((joint_action S C m hψ hC).compact S).lines
  have : BaireSpace L.X := frechet_baire _
  refine strong (L.τ.comp R.native.K.subtype) ?_ C hC x
  intro d hd y
  exact hv (fun t ↦ R.native.K.subtype (d t))
    ⟨continuous_subtypeVal.comp hd.cont,by rw [hd.zero,map_one],
      fun a b ↦ by rw [hd.add,map_mul]⟩ y

end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
