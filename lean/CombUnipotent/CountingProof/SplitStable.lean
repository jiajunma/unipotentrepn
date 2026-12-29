import CombUnipotent.CountingProof.StandardForm
import CombUnipotent.Orbit.MaximalIsotropic

/-! # J-stable null planes in Counting Definition 6.7

The plane is a subspace of the original space with its original form and J.
For the two real symplectic labels, the plane exists even though the definition
of split imposes no condition. In type D* the half dimension must be even.
-/

noncomputable section

namespace BMSZ.Counting.Standard.FormSpace
open BMSZ.Orbit BMSZ.Analysis Module

variable {s : Kind} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (A : FormSpace s V)

/-- A complex subspace stable under the specified conjugate-linear map. -/
def HalfPlane : Prop :=
  ∃ X : Submodule ℂ V, Hermitian.Stable A.J X ∧
    (∀ x ∈ X, ∀ y ∈ X, A.B x y = 0) ∧ 2 * finrank ℂ X = finrank ℂ V

/-- The two symplectic labels with real structure are split by definition. -/
def Split : Prop := s = .C ∨ s = .M ∨ A.HalfPlane

variable [FiniteDimensional ℂ V]

theorem halfPlane_iff :
    A.HalfPlane ↔ (A.form.indices ⊤).1 = (A.form.indices ⊤).2 ∧
      (quaternionic s → (A.form.indices ⊤).1 % 2 = 0) := by
  rw [← A.signature]
  constructor
  · rintro ⟨X, hj, hb, hd⟩
    have hx : Isotropic A.space X := ⟨hj, hb⟩
    have hc := hx.complement_iff_half.mpr hd
    exact (Isotropic.complement_iff_signature A.rowType (hx.maximal_of_complement hc)).mp hc
  · intro h
    obtain ⟨X, hx⟩ := Isotropic.exists_maximal A.rowType
    have hc := (Isotropic.complement_iff_signature A.rowType hx).mpr h
    exact ⟨X, hx.1.real, hx.1.null, hx.1.complement_iff_half.mp hc⟩

theorem split_iff_plane : A.Split ↔ A.HalfPlane := by
  refine ⟨?_, Or.inr ∘ Or.inr⟩
  rintro (rfl | rfl | h)
  · exact A.halfPlane_iff.mpr ⟨A.allowed, by simp [quaternionic]⟩
  · exact A.halfPlane_iff.mpr ⟨A.allowed, by simp [quaternionic]⟩
  · exact h

/-- Only D* needs an extra congruence beyond equality of the two indices.
In C* their evenness is forced by the quaternionic structure on each grade. -/
theorem split_iff :
    A.Split ↔ (A.form.indices ⊤).1 = (A.form.indices ⊤).2 ∧
      (s = .Dstar → (A.form.indices ⊤).1 % 2 = 0) := by
  rw [A.split_iff_plane, A.halfPlane_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h rfl
    exact h rfl
  · intro h hq
    have hc : s = .Cstar ∨ s = .Dstar := by
      cases s <;> simp_all [quaternionic]
    rcases hc with rfl | rfl
    · exact (A.allowed rfl).1
    · exact h rfl

theorem dstar_iff (D : FormSpace .Dstar V) :
    D.Split ↔ 4 ∣ finrank ℂ V := by
  rw [D.split_iff]
  have hd := D.dimension
  have he : (D.form.indices ⊤).1 = (D.form.indices ⊤).2 := D.allowed
  simp only [true_implies]
  omega

theorem split_of_zero (hz : finrank ℂ V = 0) : A.Split := by
  rw [A.split_iff]
  have := A.dimension
  exact ⟨by omega, fun _ ↦ by omega⟩

/-- Before choosing a top wedge, equality of signatures classifies these
pairs of forms and real structures. -/
theorem classify [FiniteDimensional ℂ W] (D : FormSpace s W) :
    (∃ e : V ≃ₗ[ℂ] W, (∀ x y, D.B (e x) (e y) = A.B x y) ∧
      ∀ x, D.J (e x) = e (A.J x)) ↔ A.form.indices ⊤ = D.form.indices ⊤ := by
  rw [← A.signature, ← D.signature]
  constructor
  · rintro ⟨e, hb, hj⟩
    have h : ClassicalSpace.Preserves A.space D.space e := ⟨rfl, rfl, hb, hj⟩
    exact h.signature
  · intro hz
    obtain ⟨e, h⟩ := (cartan_classification (C := A.space) (D := D.space) rfl rfl).mpr hz
    exact ⟨e, h.form, h.real⟩

end BMSZ.Counting.Standard.FormSpace
