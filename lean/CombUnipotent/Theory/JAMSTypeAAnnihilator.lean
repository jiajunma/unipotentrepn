import CombUnipotent.Theory.JAMSSpecialCriterion
import CombUnipotent.Theory.JAMSLinearDifferential
import CombUnipotent.Theory.JAMSUnitaryDifferential

/-! # The annihilator criteria for the real, quaternionic and unitary actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis.SectionTen.InductionStep

theorem real_iff_annihilator {n : ℕ} {X : Action (RealGL n)} {d : Family.linear.U n →ₐ[ℂ]
    Module.End ℂ X.V} (hd : Differentiates realMatrix X d) (xs : DualPart) :
    SpecialA realMatrix xs X ↔ Valid .A n xs ∧ X.Simple ∧ TypeACW realMatrix X d ∧
      Annihilator.ideal d = TypeAPacket.maximal (duflo Family.linear n) (linearChar n
      (linearValues xs)) := by
  exact specialA_iff_annihilator hd (real_spans n) xs

theorem real_iff_maximal_character {n : ℕ} {X : Action (RealGL n)} {d : Family.linear.U n →ₐ[ℂ]
    Module.End ℂ X.V} (hd : Differentiates realMatrix X d) (xs : DualPart) :
    SpecialA realMatrix xs X ↔ Valid .A n xs ∧ X.Simple ∧ TypeACW realMatrix X d ∧ Infinitesimal
      d (Subalgebra.center ℂ (Family.linear.U n)).val (linearChar n (linearValues xs)) ∧
      IsCoatom (Annihilator.ideal d) := by
  exact specialA_iff_maximal_character hd (real_spans n) xs

theorem quaternion_iff_annihilator {n : ℕ} {X : Action (QuaternionGL n)} {d : Family.linear.U (n+n)
    →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates quaternionMatrix X d) (xs : DualPart) :
    SpecialA quaternionMatrix xs X ↔ Valid .A (n+n) xs ∧ X.Simple ∧ TypeACW quaternionMatrix X d
      ∧ Annihilator.ideal d = TypeAPacket.maximal (duflo Family.linear (n+n)) (linearChar (n+n)
      (linearValues xs)) := by
  exact specialA_iff_annihilator hd (quaternion_spans n) xs

theorem quaternion_iff_maximal_character {n : ℕ} {X : Action (QuaternionGL n)} {d : Family.linear.U
    (n+n) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates quaternionMatrix X d) (xs : DualPart) :
    SpecialA quaternionMatrix xs X ↔ Valid .A (n+n) xs ∧ X.Simple ∧ TypeACW quaternionMatrix X d
      ∧ Infinitesimal d (Subalgebra.center ℂ (Family.linear.U (n+n))).val (linearChar (n+n)
      (linearValues xs)) ∧ IsCoatom (Annihilator.ideal d) := by
  exact specialA_iff_maximal_character hd (quaternion_spans n) xs

theorem unitary_iff_annihilator {cv : Bool} {s : BMSZ.Orbit.Signs} {X : Action
    (BMSZ.Theory.Paper.JAMS.Unitary cv s)} {d : Family.linear.U (s.1+s.2) →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates unitaryMatrix X d) (xs : DualPart) :
    SpecialUnitary cv s xs X ↔ (Valid .A (s.1+s.2) xs ∧ X.Simple ∧ TypeACW unitaryMatrix X d ∧
      Annihilator.ideal d = TypeAPacket.maximal (duflo Family.linear (s.1+s.2)) (linearChar
      (s.1+s.2) (linearValues xs))) ∧ (TypeAPacket.unitary (MulEquiv.refl
      (BMSZ.Theory.Paper.JAMS.Unitary cv s))).Genuine X := by
  unfold SpecialUnitary
  rw [specialA_iff_annihilator hd (unitary_spans cv s) xs]

theorem unitary_iff_maximal_character {cv : Bool} {s : BMSZ.Orbit.Signs} {X : Action
    (BMSZ.Theory.Paper.JAMS.Unitary cv s)} {d : Family.linear.U (s.1+s.2) →ₐ[ℂ] Module.End ℂ X.V}
    (hd : Differentiates unitaryMatrix X d) (xs : DualPart) :
    SpecialUnitary cv s xs X ↔ (Valid .A (s.1+s.2) xs ∧ X.Simple ∧ TypeACW unitaryMatrix X d ∧
      Infinitesimal d (Subalgebra.center ℂ (Family.linear.U (s.1+s.2))).val (linearChar
      (s.1+s.2) (linearValues xs)) ∧ IsCoatom (Annihilator.ideal d)) ∧ (TypeAPacket.unitary
      (MulEquiv.refl (BMSZ.Theory.Paper.JAMS.Unitary cv s))).Genuine X := by
  unfold SpecialUnitary
  rw [specialA_iff_maximal_character hd (unitary_spans cv s) xs]

end BMSZ.Theory.Paper.JAMS.Family
