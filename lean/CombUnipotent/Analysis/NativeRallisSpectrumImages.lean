import CombUnipotent.Analysis.NativeRallisSpectrumBounded

/-! # Closedness of the two scalar images from multiplier synthesis -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {Z : Sections R} (B : ScalarSection u (reciprocal ψ) Z)
  {n : ℕ} (D : Tube.Picture S n)

open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open Fischer.Motion Fischer.Variation
open Complex (I)


variable (C : D.Types)
variable (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ)

include S B D hs hc hr hψ

theorem images (hg : D.Arcs) (hR : D.Rows) (hm : CW.ModuleOf R Y.τ)
    (hd : Synthesis S D C)
    (a : Z.X →L[ℂ] Y.X) (b : Y.X →L[ℂ] Z.X)
    (ha : ∀ g x, a (Z.τ g x) = Y.τ g (a x)) (hb : ∀ g x, b (Y.τ g x) = Z.τ g (b x)) :
    IsClosed (Set.range a) ∧ IsClosed (Set.range b) := by
  obtain ⟨e,he,hk⟩ := identify S B
    (ScalarAdjoint.same_compact S B hψ.continuous fun t ↦
      SiegelCharacter.scalar_is_real _ (SiegelCharacter.quaternion_real _ (.inl hc) hψ t))
  have h {r : Bool} {T : Y.X →L[ℂ] Y.X} :=
    closed_of_synthesis S B D C hs hc hr hψ e he hg hR hm hd (r := r) (T := T)
  constructor
  · have ht : Switch e true (a.comp e.toContinuousLinearMap) := by
      intro g x
      change a (e (e.symm (Z.τ g (e x)))) = Y.τ g (a (e x))
      rw [e.apply_symm_apply,ha]
    have hr' : Set.range a = Set.range (a.comp e.toContinuousLinearMap) := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨e.symm z,congrArg a (e.apply_symm_apply z)⟩
      rintro ⟨y,rfl⟩
      exact ⟨e y,rfl⟩
    rw [hr']
    exact h ht (backward hk a ha)
  have ht : Switch e false (e.symm.toContinuousLinearMap.comp b) := by
    intro g x
    change e.symm (b (Y.τ g x)) = e.symm (Z.τ g (e (e.symm (b x))))
    rw [e.apply_symm_apply,hb]
  have hr' : Set.range b = e.symm ⁻¹' Set.range (e.symm.toContinuousLinearMap.comp b) := by
    ext x
    exact ⟨fun ⟨v,hv⟩ ↦ ⟨v,congrArg e.symm hv⟩,
      fun ⟨v,hv⟩ ↦ ⟨v,e.symm.injective hv⟩⟩
  rw [hr']
  exact (h ht (forward hk b hb)).preimage e.symm.continuous
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
