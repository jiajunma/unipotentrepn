import CombUnipotent.Theory.WavefrontGermCutoffs

/-! # An exact integral for the difference of contracted test functions -/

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

/-- Two Schwartz tests agree under Lie algebra descent on the Levi. -/
def Related (hp : Isotropic C P) (ν : Measure (Vertical C P))
    (φ ψ : SchwartzMap (Chart V) ℂ) : Prop :=
  ∀ x, Block hp x → ψ x = slice ν φ x

def difference (p : CharacterSpace.Parabolic L G) (A : Tests C p.source)
    (B : Tests C p.target) (b : ℕ) (φ ψ : SchwartzMap (Chart V) ℂ)
    (t : ℝ) : p.source.test :=
  p.constantTerm (B.test φ t) - (t : ℂ)^b • A.test ψ t

variable (W : Coordinates hp ν p A B) (H : Haar ν b)
    {φ ψ : SchwartzMap (Chart V) ℂ}

include H in
theorem Coordinates.difference_eq (e : Related hp ν φ ψ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (l : L) :
    (difference p A B b φ ψ t).val l = W.J l *
      ∫ v, (W.c (act (A.log l) v) - W.d l) * φ (t⁻¹ • act (A.log l) v) ∂ν := by
  have hi := H.integrable φ (A.log l) ht ht'
  have hj : Integrable (fun v ↦ W.c (act (A.log l) v) *
      φ (t⁻¹ • act (A.log l) v)) ν := by
    refine hi.norm.mono' ((W.measurable.comp (H.measurable _)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (W.left _)
  change (p.constantTerm (B.test φ t)).val l -
    (t : ℂ)^b * (A.amp l * ψ (t⁻¹ • A.log l)) = _
  simp only [sub_mul]
  rw [integral_sub hj (hi.const_mul _),integral_const_mul,H.scaled φ (A.log l) ht,
    W.transfer,W.source,e _ (W.block l t⁻¹)]
  ring

end BMSZ.Theory.WavefrontRow.Incidence.Germs
