import CombUnipotent.AC.ReesReadSection
import CombUnipotent.AC.ReesQuotientAgreement

/-! # The symbol kernel consists of shifted Laurent sections
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Filtered

variable {V X T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup T] [Module ℂ T] (F : Layers V X) (he : ∀ x, ∃ n, x ∈ F.space n)
    (b : ℤ) (j : T →ₗ[ℂ] (ℤ → X))
    (hr : j.range = ((Natural.levels F he).delay b).rees)

theorem read_symbol_zero (x : T) :
    readSymbol F he b j hr x = 0 ↔ ∃ y, ∀ i, j x i = j y (i-1) := by
  change F.lower.mkQ (Natural.sections F he b (axisSequence F he b j hr x)) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,← Natural.lower_iff]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := axis_sequence_onto F he b j hr z
    exact ⟨y,fun i ↦ congrFun (congrArg Subtype.val hz.symm) i⟩
  · rintro ⟨y,hy⟩
    exact ⟨axisSequence F he b j hr y,Subtype.ext (funext fun i ↦ (hy i).symm)⟩

theorem read_equivalence {W : Type} [AddCommGroup W] [Module ℂ W]
    (p : T →ₗ[ℂ] W) (hp : Function.Surjective p)
    (h : ∀ x, p x = 0 ↔ ∃ y, ∀ i, j x i = j y (i-1)) :
    ∃ e : W ≃ₗ[ℂ] F.Gr, ∀ x, e (p x) = readSymbol F he b j hr x :=
  linear_quotient_agreement p _ hp (read_symbol_onto F he b j hr)
    (fun x ↦ (h x).trans (read_symbol_zero F he b j hr x).symm)

end BMSZ.AC.Rees
