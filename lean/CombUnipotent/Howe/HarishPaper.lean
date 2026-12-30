import CombUnipotent.Howe.HarishLift
import CombUnipotent.Howe.SmoothHead
import CombUnipotent.Theory.JAMSNativeDerivedLaws

/-! # Lemma 10.7 for the smooth Howe representation and its isomorphism class -/

namespace BMSZ.Theory.Paper.Howe
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower BMSZ.Theory.InducedUnitary BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family
open scoped Classical ComplexConjugate Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000

/-- The standard history has an adapted basis and a unique full-path action
with the half-neutral infinitesimal character, even when the output vanishes. -/
theorem lemma_10_7 {ys : DualPart} (p : Paint ys) :
    ∃ b : BasisAt (paintedSig p), Adapted b ∧
      ∃! d : (family (paintedSig p).kind).U (paintedSig p).dim →ₐ[ℂ]
          Module.End ℂ (row_rep BMSZ.Howe.SmoothTower.standard p).V,
        Differentiates (classicalMatrix b) (row_rep BMSZ.Howe.SmoothTower.standard p) d ∧
        ∀ z : paintedInvariants p, d z.val = algebraMap ℂ _ (paintedCharacter p (fixedElement z)) := by
  obtain ⟨b, hb⟩ := adapted_exists (paintedSig p)
  refine ⟨b, hb, ?_⟩
  refine ⟨classicalDerived hb (X := row_rep BMSZ.Howe.SmoothTower.standard p)
      ((row_smooth BMSZ.Howe.SmoothTower.standard p).toSmoothModerate), ?_, ?_⟩
  · refine ⟨classical_derived_test hb (X := row_rep BMSZ.Howe.SmoothTower.standard p)
      ((row_smooth BMSZ.Howe.SmoothTower.standard p).toSmoothModerate), ?_⟩
    intro z
    exact native_paper_character p BMSZ.Howe.SmoothTower.standard hb z
  · intro d hd
    exact classical_derived_unique hb (X := row_rep BMSZ.Howe.SmoothTower.standard p)
      ((row_smooth BMSZ.Howe.SmoothTower.standard p).toSmoothModerate) hd.1

/-- The scalar in every adapted basis for every differential of any smooth
representative. The normalized oscillator choices may be made afresh. -/
theorem representative_character {ys : DualPart} (p : Paint ys) (P : Choices)
    {X : Action (groupAt p.kind p.sign).G}
    (m : Action.Match (row_rep P p) X)
    {b : BasisAt (paintedSig p)} (hb : Adapted b)
    {d : (family (paintedSig p).kind).U (paintedSig p).dim →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates (classicalMatrix b) X d)
    (z : paintedInvariants p) :
    d z.val = algebraMap ℂ _ (paintedCharacter p (fixedElement z)) := by
  let q := BMSZ.Howe.SmoothTower.quotient_after
    (Action.quotient_self (row_rep P p)) m
  rw [classical_derived_unique hb (X := X)
    (quotient_smooth p P q).toSmoothModerate hd]
  exact native_quotient_paper p P hb q z

/-- Precisely on a nonzero output one can read off the invariant kernel
from the vanishing of the operators. -/
theorem invariant_kernel_iff {ys : DualPart} (p : Paint ys) (P : Choices)
    {X : Action (groupAt p.kind p.sign).G}
    (m : Action.Match (row_rep P p) X)
    {b : BasisAt (paintedSig p)} (hb : Adapted b)
    {d : (family (paintedSig p).kind).U (paintedSig p).dim →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates (classicalMatrix b) X d)
    [Nontrivial X.V]
    (z : paintedInvariants p) :
    z.val ∈ paintedKernel p ↔ ∀ x : X.V, d z.val x = 0 := by
  let q := BMSZ.Howe.SmoothTower.quotient_after (Action.quotient_self (row_rep P p)) m
  rw [classical_derived_unique hb (X := X) (quotient_smooth p P q).toSmoothModerate hd]
  constructor
  · intro hz
    exact native_quotient_kernel p P hb q hz
  · intro h
    obtain ⟨v, hv⟩ : ∃ v : X.V, v ≠ 0 := exists_ne 0
    have hv0 := h v
    rw [native_quotient_paper p P hb q z, Module.algebraMap_end_apply] at hv0
    have hχ : paintedCharacter p (fixedElement z) = 0 :=
      (smul_eq_zero.mp hv0).resolve_right hv
    rw [paintedKernel, classical_kernel_character (signature_classicalSize _) (painted_length p)]
    exact ⟨fixedElement z, rfl, z.prop, hχ⟩

end BMSZ.Theory.Paper.Howe
