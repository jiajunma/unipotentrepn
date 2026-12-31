import CombUnipotent.Annihilator.HighestProofs
import CombUnipotent.Annihilator.CharacterFaithful
import CombUnipotent.Annihilator.ClassProfile
import CombUnipotent.Annihilator.OrdinaryProfile
import CombUnipotent.Annihilator.Lift

/-! # The ordinary character numerator is supported on the shifted orbit -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)

/-- The factors of each Verma module stay in its full central block.
Triangular elimination therefore works before any tensor translations. -/
theorem numerator_support {ν μ : B.Weight} (hr : R.RegularWeight ν)
    (hm : ∀ w : R.weyl, μ ≠ w.val ν) :
    R.denominator (R.profile (Y.obj (Z.label ν))) μ = 0 := by
  let : Finite R.weyl := R.finite_weyl
  let : BMSZ.Counting.Continuation.AV.OrdinaryBasis R := ⟨R.verma_pbw⟩
  let f := (LinearMap.proj μ).comp (R.denominator.comp (R.character Y))
  obtain ⟨r,h⟩ := Z.triangular ν hr
  have hspan := triangular_span (LinearMap.ker f) (fun w : R.weyl ↦ Z.label (w.val ν)) r
    (fun w ↦ Z.factors (w.val ν)) (by
      intro w
      rw [LinearMap.mem_ker]
      change R.denominator (R.character Y (Z.verma (w.val ν))) μ = 0
      rw [Z.verma_difference R.positive_cartan,ite_eq_right (hm w)]) h
  have he : irrBasis I (Z.label ν) ∈ LinearMap.ker f := by
    apply hspan
    exact Submodule.subset_span ⟨Z.label ν,⟨1,rfl⟩,rfl⟩
  rw [LinearMap.mem_ker] at he
  change R.denominator (R.character Y (irrBasis I (Z.label ν))) μ = 0 at he
  rwa [R.character_simple] at he

theorem numerator_top (ν : B.Weight) :
    R.denominator (R.profile (Y.obj (Z.label ν))) ν = 1 := by
  obtain ⟨H,hH⟩ := R.positive_cartan
  let p := R.profile (Y.obj (Z.label ν))
  have e (l : List R.positive) (μ : B.Weight) (hm : (ν H).re ≤ (μ H).re) :
      R.difference l p μ = p μ := by
    induction l generalizing μ with
    | nil => rfl
    | cons a l ih =>
      have h : (ν H).re < ((μ+a.val) H).re := by
        rw [LinearMap.add_apply,Complex.add_re]
        linarith [hH a]
      have hn : ν ≠ μ+a.val := fun eq ↦ h.ne (by rw [eq])
      rw [R.difference_step,ih μ hm,ih _ h.le]
      exact sub_eq_self.mpr (Z.vanishes_below H hH ν _ h.le hn)
  exact (e _ _ le_rfl).trans (Z.top_value ν)

end Standards

end BMSZ.Counting.Continuation.AV
