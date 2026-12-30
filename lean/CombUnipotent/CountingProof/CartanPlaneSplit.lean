import CombUnipotent.CountingProof.CartanPlaneTest

/-! # The split condition after forgetting the Cartan action -/

noncomputable section
namespace BMSZ.Counting.Standard.CartanPlane
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard
open BMSZ.Counting.Roots Module DualPart
open scoped Classical Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {G : Type*} [Group G] {s : Kind}

theorem restrict {L M : Subgroup (V ≃ₗ[ℂ] V)} (hle : L ≤ M)
    (k : ℕ) (f : Family) (A : Space V f) :
    Test k M f A → Test k L f A := by
  have res {P : V →ₗ[ℂ] V} (h : Held M P) : Held L P := fun g hg ↦ h g (hle hg)
  cases f with
  | AR | AH => exact id
  | A | cover | classical _ =>
    rintro ⟨P, hp, hg, he⟩
    exact ⟨P, hp, res hg, he⟩

theorem unitary_bot (A : UnitaryData V) {k : ℕ} (hd : finrank ℂ V = k) :
    Test k ⊥ .A A ↔ SplitTest (V := V) .A A := by
  have h := unitary_iff k (MonoidHom.id _) ⊥ A
  rw [Subgroup.map_bot] at h
  simp only [bot_le, true_and] at h
  exact h.trans (unitary_split_rank A hd)

theorem cover_bot (A : UnitaryData V) {k : ℕ} (hd : finrank ℂ V = k) :
    Test k ⊥ .cover A ↔ SplitTest (V := V) .cover A :=
  unitary_bot A hd

theorem classical_bot (A : ClassicalData s V) (k : ℕ) :
    Test k ⊥ (.classical s) A ↔
      ∃ X : Submodule ℂ V, Isotropic A.space X ∧ finrank ℂ X = k := by
  have h := classical_iff k (MonoidHom.id _) ⊥ A
  rw [Subgroup.map_bot] at h
  simp only [bot_le, true_and] at h
  exact h

theorem classical_witt (A : ClassicalData s V) (k : ℕ) :
    Test k ⊥ (.classical s) A ↔
      k ≤ (A.form.indices ⊤).1 ∧ k ≤ (A.form.indices ⊤).2 ∧ (quaternionic s → k % 2 = 0) :=
  (classical_bot A k).trans (bilinear_dimension A k)

theorem classical_split (A : ClassicalData s V) {k : ℕ} (hd : finrank ℂ V = 2 * k) :
    Test k ⊥ (.classical s) A ↔ SplitTest (V := V) (.classical s) A :=
  (classical_bot A k).trans (half_space A hd)

theorem unitary_even (k : ℕ) (L : Subgroup (V ≃ₗ[ℂ] V)) (A : UnitaryData V)
    (h : Test k L .A A) : k % 2 = 0 := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  omega

theorem original_plane {xs : DualPart} (h : DualOrbit xs (BMSZ.Counting.root s))
    (A : ClassicalData (badKind s) V) (hb : A.form.indices ⊤ = badIndices s (nb xs s)) :
    Test (nb xs s) ⊥ (.classical (badKind s)) A := by
  apply (classical_witt A _).mpr
  rw [hb]
  exact ⟨le_rfl, Nat.le_add_right _ _, bad_witt h⟩

theorem original_split {xs : DualPart} (h : DualOrbit xs (BMSZ.Counting.root s))
    (A : ClassicalData (badKind s) V) (hb : A.form.indices ⊤ = badIndices s (nb xs s)) :
    SplitTest (V := V) (.classical (badKind s)) A ↔ s ≠ .B := by
  constructor
  · intro hs he
    subst s
    exact (extra_line A hb).1 hs
  intro hs
  have hd := original_dim A hb
  rw [if_neg hs, Nat.add_zero] at hd
  exact (classical_split A hd).mp (original_plane h A hb)

theorem original_model {xs : DualPart} (h : DualOrbit xs (BMSZ.Counting.root s)) :
    let k := nb xs s
    let A := model (badKind s) (badIndices s k)
    Test k ⊥ (.classical (badKind s)) A ∧
      (SplitTest (.classical (badKind s)) A ↔ s ≠ .B) :=
  ⟨original_plane h _ (model_indices (bad_ok s _)),
    original_split h _ (model_indices (bad_ok s _))⟩

end BMSZ.Counting.Standard.CartanPlane
