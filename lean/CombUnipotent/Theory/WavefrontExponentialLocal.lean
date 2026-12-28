import CombUnipotent.Theory.WavefrontExponentialSlice
import CombUnipotent.Theory.WavefrontVerticalCut

/-! # A common cutoff on the active exponential fibres -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace ExponentialFibre

attribute [local instance] CharacterSpace.Parabolic.measK CharacterSpace.Parabolic.measN

variable {L G : Type} [Group L] [Group G] {p : CharacterSpace.Parabolic L G}
    {A : Tests C p.source} {B : Tests C p.target}
    {κ : p.K → C.compactGroup} {dR : Measure (realRadical C P)}
    {ψ : Chart V → ℂ} {l : L}

/-- The amplitude outside the exponential window is zero on the whole fibre.
On active fibres the determinant of the Levi exponential stays away from zero. -/
structure LocalCharts (hp : Isotropic C P) (p : CharacterSpace.Parabolic L G)
    (A : Tests C p.source) (B : Tests C p.target) (dR : Measure (realRadical C P)) where
  matrix : A.matrix = B.matrix.comp p.embed
  diagonal : ∀ l, Block hp (A.log l)
  κ : p.K → C.compactGroup
  compact : MeasurePreserving κ p.dk (compactHaar C)
  ψ : Chart V → ℂ
  smooth : Continuous ψ
  support : HasCompactSupport ψ
  small : ∀ z, ‖ψ z‖ ≤ 1
  unit : ψ =ᶠ[𝓝 0] fun _ ↦ 1
  active : Set L
  outside : Window p A B active
  fibre : ∀ l ∈ active, Slice p A B κ dR ψ l
  lower : ∃ ε : ℝ, 0 < ε ∧ ∀ l h, ε ≤ (fibre l h).a
  source : ∀ l h, A.amp l = density (fibre l h).a * ψ (A.log l)

namespace LocalCharts

variable {hp : Isotropic C P} (q : LocalCharts hp p A B dR)

def multiplier (l : L) :=
  if h : l ∈ q.active then density (q.fibre l h).a else 0

theorem source_eq (l : L) : A.amp l = q.multiplier l * q.ψ (A.log l) := by
  by_cases h : l ∈ q.active
  · rw [multiplier, dite_eq_left h, q.source l h]
  rw [multiplier, dite_eq_right h,zero_mul]
  exact (q.outside l h).1

theorem bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ l, ‖q.multiplier l‖ ≤ K := by
  obtain ⟨ε,hε,h⟩ := q.lower
  have hr := Real.sqrt_pos.mpr hε
  refine ⟨(Real.sqrt ε)⁻¹,by positivity,fun l ↦ ?_⟩
  by_cases he : l ∈ q.active
  · rw [multiplier,dite_eq_left he,density,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_anti₀ hr (Real.sqrt_le_sqrt (h l he))
  rw [multiplier,dite_eq_right he,norm_zero]
  positivity

end LocalCharts

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
