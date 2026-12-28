import CombUnipotent.Theory.GoodIntegralOscillatorTubePicture

/-! # The scalar labels are the determinant lines -/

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

namespace Picture
variable {D : Picture B n} (T : Types D) {x y : Fin n → ℤ} {i : Fin n}

include T

theorem line (t : Fin (2*n+1)) :
    T.label (SiegelTube.scalar n t) = ℂ ∙ D.embed false (-(t.val:ℤ)) 1 := by
  have ht : Antitone (SiegelTube.scalar n t) := fun _ _ _ ↦ le_rfl
  have hp : Model 1 (liftWeight (SiegelTube.scalar n t) (-(t.val:ℤ))) := by
    have h : liftWeight (SiegelTube.scalar n t) (-(t.val:ℤ)) = 0 := by
      funext i
      simp [liftWeight,SiegelTube.scalar]
    rw [h]
    exact .unit
  have h := T.vector false _ ht _ 1 hp
  have he : ℂ ∙ D.embed false (-(t.val:ℤ)) 1 ≤ T.label (SiegelTube.scalar n t) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h.1)
  have hs := Quat.simple B (D.mode t.val)
  exact le_antisymm ((T.simple _ ht).simple _ he hs.stable hs.nonzero) he

theorem character (t : Fin (2*n+1)) :
    ∀ v ∈ T.label (SiegelTube.scalar n t),
      SiegelSteps.OnLine L (SiegelFourier.power (Quat.det R) ((t.val:ℤ) - n)) v := by
  rw [line T]
  exact Quat.acts B (D.mode t.val)

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
