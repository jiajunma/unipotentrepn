import CombUnipotent.Theory.MixedBoundFilteredForm

/-! # Leading symbols modulo the graded left ideal -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


abbrev GradedQuotient :=
  (filtration B).Gr ⧸ (graded_ideal B I.asIdeal).restrictScalars ℂ

def principal : (B.V ^ n : Submodule ℂ R) →ₗ[ℂ] GradedQuotient B I :=
  ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ.comp ((filtration B).term (n+1))

def preceding := ((filtration B).space n).map (space I).mkQ

theorem principal_zero (x : (B.V ^ n : Submodule ℂ R)) :
    principal B I n x = 0 ↔ (space I).mkQ x.val ∈ preceding B I n := by
  refine (Submodule.Quotient.mk_eq_zero ((graded_ideal B I.asIdeal).restrictScalars ℂ)
    (x := (filtration B).term (n+1) x)).trans ?_
  change (filtration B).term (n+1) x ∈ firstTerms (filtration B) (space I) ↔ _
  constructor
  · rintro ⟨z,hz,he⟩
    have hm : (filtration B).pureSection (n+1) x - z ∈ (filtration B).lower := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (filtration B).lower.mkQ (_ - z) = 0
      rw [map_sub,he]
      exact sub_self _
    have hh := hm n
    change (if n+1 = n+1 then x.val else 0) - z.val (n+1) ∈ (filtration B).space n at hh
    rw [ite_eq_left rfl] at hh
    refine ⟨_,hh,?_⟩
    rw [map_sub,show (space I).mkQ (z.val (n+1)) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (hz _),sub_zero]
  · rintro ⟨y,hy,he⟩
    have hi : x.val - y ∈ space I := (Submodule.Quotient.eq _).mp he.symm
    let w : (filtration B).space (n+1) := ⟨y,(filtration B).mono (Nat.le_succ n) hy⟩
    have hz : (filtration B).term (n+1) w = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      intro j
      change (if j+1 = n+1 then y else 0) ∈ (filtration B).space j
      split
      · next e => exact (Nat.succ.inj e).symm ▸ hy
      exact zero_mem _
    have ha := firstTerms_mem (F := filtration B) (S := space I)
      (x := (⟨x.val,x.prop⟩ : (filtration B).space (n+1)) - w) hi
    rwa [map_sub,hz,sub_zero] at ha

end BMSZ.Theory.MixedBound
