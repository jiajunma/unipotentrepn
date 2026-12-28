import CombUnipotent.Theory.WavefrontGermJacobian

/-! # Separating the two cutoffs uniformly on the exponential charts -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

variable {p : CharacterSpace.Parabolic L G} {A : Tests C p.source} {B : Tests C p.target}
    {hp : Isotropic C P} {ν : Measure (Vertical C P)} {b : ℕ}
variable (W : Coordinates hp ν p A B)

theorem Coordinates.separation :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ l, W.J l ≠ 0 → ∀ v : Vertical C P,
      W.c (act (A.log l) v) - W.d l ≠ 0 →
        1 + ‖chart v.R‖ ≤ D * ‖act (A.log l) v‖ := by
  obtain ⟨δ,hδ,h⟩ := W.near
  obtain ⟨K,hK,hk⟩ := W.projection
  refine ⟨δ⁻¹ + K,by positivity,?_⟩
  intro l hl v hv
  have hd : δ ≤ ‖act (A.log l) v‖ :=
    le_of_not_gt (fun he ↦ hv (sub_eq_zero.mpr (h l hl v he)))
  rw [add_mul]
  exact add_le_add ((le_inv_mul_iff₀ hδ).mpr (by simpa using hd)) (hk _ _)

theorem Coordinates.transfer (φ : SchwartzMap (Chart V) ℂ) (t : ℝ) (l : L) :
    (p.constantTerm (B.test φ t)).val l =
      W.J l * ∫ v, W.c (act (A.log l) v) * φ (t⁻¹ • act (A.log l) v) ∂ν := by
  rw [p.integral]
  exact W.jacobian (fun x ↦ φ (t⁻¹ • x))
    (φ.continuous.comp (continuous_id.const_smul t⁻¹)) l

end BMSZ.Theory.WavefrontRow.Incidence.Germs
