import CombUnipotent.CountingProof.Relevant
import CombUnipotent.Orbit.WittIndex

/-! # Real isotropic spaces in Counting Proposition 2.19 and (2.13) -/

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {s : Kind} {xs : DualPart} {z : Signs} {i : Branch}

/-- The test on a specific real form, before matching the SO orientation.
The parity constraint on quaternionic flags follows from the dual rows. -/
theorem fits_iff_isotropic (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : C.gradingSignature = z) :
    Fits xs s z ↔ ∃ P : Submodule ℂ V, Isotropic C P ∧ finrank ℂ P = nb xs s := by
  rw [Isotropic.exists_iff hs,hz]
  exact ⟨fun hf ↦ ⟨hf.1,hf.2,nb_even h⟩,fun ⟨h₁,h₂,_⟩ ↦ ⟨h₁,h₂⟩⟩

theorem middle_signature (hz : C.gradingSignature = z) (hp : Isotropic C P)
    (hr : finrank ℂ P = nb xs s) :
    hp.adapted.space.gradingSignature = reduced xs s z := by
  rw [← hz,hp.signature,reduced,TypeA.residual,hr]
  simp

/-- In (2.13) the real form on the specified complement of X is
exactly G_g. This also checks the total dimension and the parity of
the two quaternionic indices. -/
theorem middle_form (h : DualOrbit xs (root s)) (hz : Form xs s C.gradingSignature)
    (hp : Isotropic C P) (hr : finrank ℂ P = nb xs s) :
    Form (good xs s) s hp.adapted.space.gradingSignature := by
  rw [middle_signature rfl hp hr]
  have hf : Fits xs s C.gradingSignature := by
    unfold Fits; rw [← hr]; exact hp.bounds
  exact reduced_form h hz hf

/-- The numerical relevance condition as an existence statement on
the original B,J,L space with its chosen very even orientation. -/
theorem prop_2_19_flags (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : C.gradingSignature = z) :
    Relevant xs s z i ↔
      (∃ (P : Submodule ℂ V) (hp : Isotropic C P), finrank ℂ P = nb xs s ∧
        RowType hp.adapted.space s 0 ∧
        hp.adapted.space.gradingSignature = reduced xs s z) ∧
      (Exceptional xs s → i = .I) := by
  rw [Relevant,fits_iff_isotropic h hs hz]
  refine and_congr_left' ⟨?_,?_⟩
  · rintro ⟨P,hp,hr⟩
    exact ⟨P,hp,hr,hp.adapted.row hs,middle_signature hz hp hr⟩
  · rintro ⟨P,hp,hr,_⟩
    exact ⟨P,hp,hr⟩

/-- For C, M and D* the necessary real isotropic subspace always
exists on a form of the prescribed dimension. -/
theorem balanced_axis (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (ho : oddFree s = false) :
    ∃ P : Submodule ℂ V, Isotropic C P ∧ finrank ℂ P = nb xs s :=
  (fits_iff_isotropic h hs rfl).mp (fits_balanced h hz ho)

end BMSZ.Counting
