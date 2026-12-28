import CombUnipotent.Theory.GoodIntegralOscillatorCWLength
import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationFrechet

/-! # Weak derivatives on actual scalar sections and oscillator quotients -/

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

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

open Moment

variable {V J : Type} [AddCommGroup V] [Module ℂ V]
  {P : Moment.Paths V R.G J} (hp : ∀ i, Direction (P.line i))

include hp in
theorem section_diff {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections R}
    (b : ScalarSection u ψ L) (h : Continuous ψ) :
    Nonempty (Differential P L.τ) := by
  obtain ⟨m⟩ := Directional.native_multiplication u
  have hv := Directional.induced_first b m h
  choose D hD using fun i x ↦ hv (P.line i) (hp i) x
  have := Moment.separating (X := L.X)
  let d (i : J) : Module.End ℂ L.X := {
    toFun := D i
    map_add' := by
      intro x y
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro f
      apply (hD i (x+y) f).unique
      simp only [map_add]
      exact (hD i x f).fun_add (hD i y f)
    map_smul' := by
      intro c x
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro f
      apply (hD i (c • x) f).unique
      simp only [map_smul,smul_eq_mul,RingHom.id_apply]
      exact (hD i x f).const_mul c }
  exact ⟨d,hD⟩

include hp in
theorem lift_diff {A U S : ClassicalGroup} {l m n : ℕ}
    (d : ClassicalGroup.Diagram S A U R l m n) :
    Nonempty (Differential P (residual d.ambient)) := by
  choose Z hZ using fun i ↦ SiegelFrobenius.derivative d (hp i)
  let D : Differential P (Symplectic.target d.ambient).act :=
    ⟨fun i ↦ (Z i).toLinearMap,hZ⟩
  let N := relations (Symplectic.source d.ambient)
  exact D.exists_quotient N.mkQL (fun _ _ ↦ rfl) N.mkQ_surjective

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
