import CombUnipotent.Theory.GoodIntegralOscillatorTubeRotated

/-! # Cyclic compact subspaces in the scalar series -/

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
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum
open Motion

def generated (L : Sections R) (v : L.X) : Submodule ℂ L.X :=
  Submodule.span ℂ (Set.range fun k : R.native.K ↦ L.τ (R.native.K.subtype k) v)

theorem contains (v : L.X) : v ∈ generated L v := by
  apply Submodule.subset_span
  exact ⟨1,by simp only [map_one]; rfl⟩

theorem generated_le {W : Submodule ℂ L.X} (hw : Stable L W) {v : L.X} (hv : v ∈ W) :
    generated L v ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact hw k v hv

theorem stable_generated (v : L.X) : Stable L (generated L v) := by
  intro k x hx
  refine (show generated L v ≤ (generated L v).comap (L.τ k.val).toLinearMap
    from Submodule.span_le.mpr ?_) hx
  rintro _ ⟨a,rfl⟩
  apply Submodule.subset_span
  refine ⟨k*a,?_⟩
  simp only [map_mul]
  rfl

theorem finite_generated {v : L.X} (hv : FineExterior.RightFinite (B.compact v)) :
    FiniteDimensional ℂ (generated L v) := by
  let T := FineSections.orbit (B.compact v)
  have h : FiniteDimensional ℂ T := FineSections.orbit_finite hv
  let l : L.X →ₗ[ℂ] C(R.native.K,ℂ) :=
    { toFun := B.compact, map_add' := map_add _, map_smul' := map_smul _ }
  have he : generated L v ≤ T.comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply Submodule.subset_span
    exact ⟨a,ContinuousMap.ext fun x ↦ (SiegelFourier.translate B v x a).symm⟩
  let t : generated L v →ₗ[ℂ] T :=
    (l.comp (generated L v).subtype).codRestrict T (fun w ↦ he w.prop)
  refine FiniteDimensional.of_injective t ?_
  exact fun _ _ h ↦ Subtype.ext (B.inj (congrArg Subtype.val h))

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
