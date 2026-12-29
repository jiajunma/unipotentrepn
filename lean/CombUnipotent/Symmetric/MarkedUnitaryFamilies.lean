import CombUnipotent.Symmetric.MarkedGenuine

/-! # Existence and uniqueness in both unitary cases at the unmodified differential -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked

variable {n : ℕ} (x : Marked n)

theorem ordinary_subsingleton (w : Fin n → ℤ) : Subsingleton (x.Ordinary true w) := by
  constructor
  intro γ δ
  apply Ordinary.ext
  intro ν z
  obtain ⟨v, rfl⟩ := x.ray_onto z
  exact ((weight_iff _ _).mp (γ.differential ν) v).trans
    ((weight_iff _ _).mp (δ.differential ν) v).symm

/-- The input weight still includes the half determinant on a covered
factor. A genuine character is required at every translate. -/
def unitaryFamily (cv : Bool) (w : Fin n → ℤ) :=
  if cv then x.Genuine w else x.Ordinary true w

variable (cv : Bool) (o : S n) (C : Fin n → Fin n → Prop) (w : Fin n → ℤ)

abbrev unitaryParameters := x.unitaryFamily cv (x.shifted true false o C w)

theorem remove_half :
    x.shifted true true o C w = x.shifted true false o C w - 1 := by
  funext i
  simp [shifted]

def unitaryEquiv : x.unitaryParameters cv o C w ≃ x.Ordinary true (x.shifted true cv o C w) := by
  cases cv
  · exact Equiv.refl _
  · rw [remove_half]
    exact x.genuineEquiv _

theorem unitary_subsingleton : Subsingleton (x.unitaryParameters cv o C w) := by
  letI := x.ordinary_subsingleton (x.shifted true cv o C w)
  exact (x.unitaryEquiv cv o C w).injective.subsingleton

theorem unitary_family_iff :
    Nonempty (x.unitaryParameters cv o C w) ↔ x.circleTest true (x.shifted true cv o C w) :=
  (x.unitaryEquiv cv o C w).nonempty_congr.trans (x.ordinary_iff _ _)

theorem unitary_unique :
    Nonempty (Unique (x.unitaryParameters cv o C w)) ↔ x.circleTest true (x.shifted true cv o C w) := by
  letI := x.unitary_subsingleton cv o C w
  rw [← x.unitary_family_iff]
  exact ⟨fun ⟨h⟩ ↦ ⟨h.default⟩, fun ⟨γ⟩ ↦ ⟨⟨⟨γ⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩

theorem unitary_compatible :
    Nonempty (Unique (x.unitaryParameters cv o C w)) ↔ x.compatible true cv w :=
  (x.unitary_unique cv o C w).trans (x.period_test_iff _ _ _ _ _)

theorem unitary_coset {p : ℕ} (h : Roots.Coset p w) :
    Nonempty (Unique (x.unitaryParameters cv o C w)) ↔
      p ≠ Roots.goodBit n (TypeA.unitaryLabel cv) ∨ x.perfect :=
  (x.unitary_unique cv o C w).trans (x.unitary_test cv o C w h)

end BMSZ.Counting.Symmetric.Marked
