import CombUnipotent.Symmetric.MarkedRealCartan
import CombUnipotent.Symmetric.MarkedLineConjugacy
import CombUnipotent.Symmetric.MarkedUnitaryExistence
import CombUnipotent.Symmetric.MarkedLinearExistence

/-! # The centralizers of real Cartan subalgebras in type A -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {W G : Type*} [AddCommGroup W] [Module ℂ W] [Group G] {n : ℕ} {q : Bool}

/-- A full centralizer in the given group. The Cartan condition on the
real Lie subalgebra is nilpotence and equality with its normalizer. -/
def IsCartanGroup (R : LieSubalgebra ℝ (End ℂ W)) (ρ : G →* W ≃ₗ[ℂ] W)
    (H : Subgroup G) : Prop :=
  ∃ A : LieSubalgebra ℝ R, A.IsCartanSubalgebra ∧ realCentralizer A ρ = H

variable [FiniteDimensional ℂ W]

theorem linear_group_of_frame {X : LinearData q W} {x : Marked n} {B : Basis (Fin n) ℂ W}
    (h : x.LinearFrame X B) (ρ : G →* W ≃ₗ[ℂ] W) :
    IsCartanGroup (linearLie X) ρ (Frame.lineGroup B ρ) :=
  ⟨_, (linear_intersection X h).1, realCentralizer_eq _ _ B (linear_intersection X h).2⟩

theorem unitary_group_of_frame {X : UnitaryData W} {x : Marked n} {B : Basis (Fin n) ℂ W}
    (h : x.UnitaryFrame X B) (ρ : G →* W ≃ₗ[ℂ] W) :
    IsCartanGroup (unitaryLie X) ρ (Frame.lineGroup B ρ) :=
  ⟨_, (unitary_intersection X h).1, realCentralizer_eq _ _ B (unitary_intersection X h).2⟩

theorem linear_group_iff (X : LinearData q W) (H : Subgroup X.group)
    (hd : finrank ℂ W = n) :
    IsCartanGroup (linearLie X) X.group.subtype H ↔
      ∃ (x : Marked n) (B : Basis (Fin n) ℂ W),
        x.LinearFrame X B ∧ (q = true → x.perfect) ∧ H = Frame.lineGroup B X.group.subtype := by
  constructor
  · rintro ⟨A, h, rfl⟩
    obtain ⟨x, B, hx, he, _⟩ := (linear_cartan_iff X A hd).mp h
    exact ⟨x, B, hx, ((linear_frame_iff x X).mp ⟨B, hx⟩).2, realCentralizer_eq _ _ B he⟩
  · rintro ⟨_, _, hx, _, rfl⟩
    exact linear_group_of_frame hx _

theorem unitary_group_iff (X : UnitaryData W) (ρ : G →* W ≃ₗ[ℂ] W)
    (H : Subgroup G) (hd : finrank ℂ W = n) :
    IsCartanGroup (unitaryLie X) ρ H ↔
      ∃ (x : Marked n) (B : Basis (Fin n) ℂ W) (h : x.UnitaryFrame X B),
        h.signed = x ∧ x.profile.signature = X.form.indices ⊤ ∧ H = Frame.lineGroup B ρ := by
  constructor
  · rintro ⟨A, h, rfl⟩
    obtain ⟨x, B, hx, eq, he, _⟩ := (unitary_cartan_iff X A hd).mp h
    exact ⟨x, B, hx, eq, eq ▸ hx.signature, realCentralizer_eq _ _ B he⟩
  · rintro ⟨_, _, hx, _, _, rfl⟩
    exact unitary_group_of_frame hx _

open Standard.UnitaryBlocks BMSZ.UnitaryFock.Covariant Signature

theorem sheet_group_iff (g : BMSZ.UnitaryFock.GroupLabel) (H : Subgroup (group g))
    (hd : finrank ℂ (V g) = n) :
    IsCartanGroup (unitaryLie (signatureSpace g)) (Sheet.linear g) H ↔
      ∃ (x : Marked n) (B : Basis (Fin n) ℂ (V g)) (h : x.UnitaryFrame (signatureSpace g) B),
        h.signed = x ∧ x.profile.signature = g.2 ∧ H = Sheet.Lines B := by
  rw [unitary_group_iff _ _ H hd, signature_indices]

end BMSZ.Counting.Symmetric.Marked.Cartan
