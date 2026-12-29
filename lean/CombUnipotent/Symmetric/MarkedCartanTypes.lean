import CombUnipotent.Symmetric.MarkedCartanGroup

/-! # Ranges and conjugacy for the full real Cartan centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock.Covariant Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {n : ℕ} {q : Bool}
  {X : LinearData q W} {Y : UnitaryData W} {g : BMSZ.UnitaryFock.GroupLabel}

def LinearType (X : LinearData q W) (x : Marked n) (H : Subgroup X.group) : Prop :=
  ∃ B : Basis (Fin n) ℂ W, x.LinearFrame X B ∧ H = Frame.lineGroup B X.group.subtype

def UnitaryType (Y : UnitaryData W) (x : Marked n) (H : Subgroup Y.group) : Prop :=
  ∃ (B : Basis (Fin n) ℂ W) (h : x.UnitaryFrame Y B),
    h.signed = x ∧ H = Frame.lineGroup B Y.group.subtype

def SheetType (g : BMSZ.UnitaryFock.GroupLabel) (x : Marked n) (H : Subgroup (group g)) : Prop :=
  ∃ (B : Basis (Fin n) ℂ (V g)) (h : x.UnitaryFrame (signatureSpace g) B),
    h.signed = x ∧ H = Sheet.Lines B

variable {x y : Marked n}

theorem LinearType.conjugate_iff {H K : Subgroup X.group} (hh : LinearType X x H)
    (hk : LinearType X y K) :
    (∃ u : X.group, H.map (MulAut.conj u).toMonoidHom = K) ↔
      y.bare.profile = x.bare.profile := by
  obtain ⟨_, bh, rfl⟩ := hh
  obtain ⟨_, bk, rfl⟩ := hk
  exact linear_conjugate_iff bh bk

theorem UnitaryType.conjugate_iff {H K : Subgroup Y.group} (hh : UnitaryType Y x H)
    (hk : UnitaryType Y y K) :
    (∃ u : Y.group, H.map (MulAut.conj u).toMonoidHom = K) ↔ y.profile = x.profile := by
  obtain ⟨_, bh, eh, rfl⟩ := hh
  obtain ⟨_, bk, ek, rfl⟩ := hk
  simpa only [eh, ek] using unitary_conjugate_iff bh bk

theorem SheetType.conjugate_iff {H K : Subgroup (group g)} (hh : SheetType g x H)
    (hk : SheetType g y K) :
    (∃ u : group g, H.map (MulAut.conj u).toMonoidHom = K) ↔ y.profile = x.profile := by
  obtain ⟨_, bh, eh, rfl⟩ := hh
  obtain ⟨_, bk, ek, rfl⟩ := hk
  simpa only [eh, ek] using sheet_conjugate_iff bh bk

variable [FiniteDimensional ℂ W]

theorem linear_types (X : LinearData q W) (x : Marked n) :
    (∃ H, IsCartanGroup (linearLie X) X.group.subtype H ∧ LinearType X x H) ↔
      finrank ℂ W = n ∧ (q = true → x.perfect) := by
  rw [← linear_frame_iff]
  constructor
  · rintro ⟨_, _, B, h, _⟩
    exact ⟨B, h⟩
  · rintro ⟨B, h⟩
    exact ⟨_, linear_group_of_frame h _, B, h, rfl⟩

theorem unitary_types (Y : UnitaryData W) (x : Marked n) :
    (∃ H, IsCartanGroup (unitaryLie Y) Y.group.subtype H ∧ UnitaryType Y x H) ↔
      x.profile.signature = Y.form.indices ⊤ := by
  rw [← unitary_frame_iff]
  constructor
  · rintro ⟨_, _, B, h, e, _⟩
    exact ⟨B, h, e⟩
  · rintro ⟨B, h, e⟩
    exact ⟨_, unitary_group_of_frame h _, B, h, e, rfl⟩

theorem sheet_types (g : BMSZ.UnitaryFock.GroupLabel) (x : Marked n) :
    (∃ H, IsCartanGroup (unitaryLie (signatureSpace g)) (Sheet.linear g) H ∧ SheetType g x H) ↔
      x.profile.signature = g.2 := by
  rw [← sheet_frame_iff]
  constructor
  · rintro ⟨_, _, B, h, e, _⟩
    exact ⟨B, h, e⟩
  · rintro ⟨B, h, e⟩
    exact ⟨_, unitary_group_of_frame h _, B, h, e, rfl⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
