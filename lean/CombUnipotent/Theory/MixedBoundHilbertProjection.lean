import CombUnipotent.Theory.MixedBoundHilbertOrder

/-! # Homogeneous projections of the symbol quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


def section_component : (filtration B).sections →ₗ[ℂ] GradedQuotient B I where
  toFun z := principal B I n ⟨z.val (n+1),z.prop.1 (n+1)⟩
  map_add' z w := map_add (principal B I n) ⟨z.val (n+1),z.prop.1 (n+1)⟩
    ⟨w.val (n+1),w.prop.1 (n+1)⟩
  map_smul' c z := map_smul (principal B I n) c ⟨z.val (n+1),z.prop.1 (n+1)⟩

def lifted_component : (filtration B).Gr →ₗ[ℂ] GradedQuotient B I :=
  (filtration B).lower.liftQ (section_component B I n) (by
    intro z hz
    apply LinearMap.mem_ker.mpr
    exact (principal_zero B I n ⟨z.val (n+1),z.prop.1 (n+1)⟩).mpr ⟨_,hz n,rfl⟩)

def homogeneous : End ℂ (GradedQuotient B I) :=
  ((graded_ideal B I.asIdeal).restrictScalars ℂ).liftQ (lifted_component B I n) (by
    rintro _ ⟨z,hz,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (principal_zero B I n ⟨z.val (n+1),z.prop.1 (n+1)⟩).mpr
    have he : (space I).mkQ (z.val (n+1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hz _)
    rw [he]
    exact zero_mem _)

theorem component_equal (x : (B.V ^ n : Submodule ℂ R)) :
    homogeneous B I n (principal B I n x) = principal B I n x := by
  apply congrArg (principal B I n)
  apply Subtype.ext
  exact ite_eq_left rfl

theorem component_ne {j : ℕ} (h : n ≠ j) (x : (B.V ^ j : Submodule ℂ R)) :
    homogeneous B I n (principal B I j x) = 0 := by
  refine Eq.trans (congrArg (principal B I n) ?_) (map_zero _)
  apply Subtype.ext
  exact ite_eq_right (mt Nat.succ.inj h)

end BMSZ.Theory.MixedBound
