import CombUnipotent.CountingProof.FlagClasses

/-! # The real-flag assertions of Counting Proposition 2.19 -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P Q : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {X : Branch → Submodule ℂ V} {i : Branch}

theorem exceptional_points (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : Exceptional xs s)
    (hx : FlagClasses C (nb xs s) X) (hp : Isotropic C (X .I)) :
    Relevant xs s C.gradingSignature i ↔ Realized C (X i) := by
  obtain ⟨hr,hd⟩ := (exceptional_split h hs hz).mp he
  rw [unique_relevant h hz he,hp.realized_iff ((hx.dim .I).trans (hx.dim i).symm) hd]
  cases i with
  | I => exact iff_of_true rfl ⟨1,.id _ _,fun _ ↦ rfl⟩
  | II => rw [hx.same]; simp [hr]

/-- The two labels exhaust the complex classes. They coalesce in
the nonsplit case. For D* the first representative may be taken
real and only this class has a real representative. -/
theorem prop_2_19_classes (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) :
    ∃ X : Branch → Submodule ℂ V, FlagClasses C (nb xs s) X ∧
      (Exceptional xs s → Isotropic C (X .I)) ∧
      ∀ i, Relevant xs s C.gradingSignature i ↔ Realized C (X i) := by
  by_cases he : Exceptional xs s
  · obtain ⟨P,hp,hr⟩ := balanced_axis h hs hz (by rw [he.1]; rfl)
    obtain ⟨X,hx,hi⟩ := FlagClasses.of_first (C := C) (Q := P) hp.null
    rw [hr] at hx
    have hp' : Isotropic C (X .I) := hi.symm ▸ hp
    exact ⟨X,hx,fun _ ↦ hp',fun _ ↦ exceptional_points h hs hz he hx hp'⟩
  · obtain ⟨P,hp,hr⟩ := (Null.exists_iff C (nb xs s)).mpr (by rw [dim_split h hz]; omega)
    obtain ⟨X,hx,_⟩ := FlagClasses.of_first hp
    rw [hr] at hx
    exact ⟨X,hx,fun hh ↦ (he hh).elim,
      fun i ↦ ordinary_points h hs hz he (hx.null i) (hx.dim i)⟩

/-- With an arbitrary normalized top wedge, the first representative
has a compatible basis in precisely the order required by (6.7). -/
theorem preferred_basis (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : Exceptional xs s)
    (hp : Isotropic C P) (hr : finrank ℂ P = nb xs s) {k : ℕ} (hk : nb xs s = 2*k)
    {w : Fin k ⊕ Fin k → V} (hw : Orientation.top (Orientation.gram C (Orientation.qlist C w)) = 1) :
    ∃ b : Basis (Fin (2*(2*k))) ℂ V, Orientation.gram C b = Orientation.anti (2*(2*k)) ∧
      (∀ i, i.val < 2*k → b i ∈ P) ∧
      ∀ F : V [⋀^Fin (2*(2*k))]→ₗ[ℂ] ℂ, F (Orientation.qlist C w) = F b := by
  obtain ⟨ht,hd⟩ := (exceptional_split h hs hz).mp he
  exact Orientation.remark_6_2_c hp ht.1 hd (hr.trans hk) (by rw [← hk,ht.2.2]) hw

/-- The reality criterion depends only on the complex orbit. -/
theorem realized_congr (h : SpecialMove C C.isometryGroup P Q) :
    Realized C P ↔ Realized C Q := by
  constructor
  · rintro ⟨R,hr,he⟩; exact ⟨R,hr,he.trans h⟩
  · rintro ⟨R,hr,he⟩; exact ⟨R,hr,he.trans (h.symm le_rfl)⟩

end BMSZ.Counting
