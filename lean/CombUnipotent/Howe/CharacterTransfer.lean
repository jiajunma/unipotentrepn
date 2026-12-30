import CombUnipotent.Howe.CharacterMultiplicity
import CombUnipotent.Theory.DistributionTests
import CombUnipotent.Theory.InductionSmallTransfer

/-! # Normalized transfer from ordinary filtrations and tests on standards -/

noncomputable section
namespace BMSZ.Theory.CharacterSpace.Parabolic

variable {G M I J : Type} [Group G] [Group M] {p : Parabolic M G}
    {π : I → Action G} {σ : J → Action M} {a : J →₀ ℂ} {c : I →₀ ℂ}

/-- Evaluate the two actual filtrations and extend by linearity.
Only ordinary model pairs use the normalized trace formula. -/
theorem Virtual.transfer_of_formula (t : p.Virtual σ π a c)
    (hp : p.Formula) (hs : p.source.Additive) (ht : p.target.Additive) :
    p.transfer (p.source.record σ a) = p.target.record π c := by
  induction t with
  | zero => simp
  | ordinary model left right =>
    rw [← trace_of_filtration hs left, ← trace_of_filtration ht right]
    exact LinearMap.ext fun f ↦ (hp _ _ model f).symm
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | smul z _ ih => rw [map_smul, map_smul, map_smul, ih]

/-- Compare the two presentations on a common bottom Levi using the actual
test spaces. No normalized formula is required on the intermediate map p. -/
theorem Stages.transfer_of_formula {H L : Type} [Group H] {q : Parabolic H M}
    {r : Parabolic H G} {τ : L → Action H} {z : L →₀ ℂ}
    (t : Stages p q r) (hq : q.Formula) (hr : r.Formula)
    (bottom : q.source.Additive) (middle : p.source.Additive) (top : p.target.Additive)
    (left : q.Virtual τ σ z a) (right : r.Virtual τ π z c) :
    p.transfer (p.source.record σ a) = p.target.record π c :=
  t.comparison (left.transfer_of_formula hq bottom (t.middle ▸ middle))
    (right.transfer_of_formula hr (t.bottom ▸ bottom) (t.top ▸ top))

end BMSZ.Theory.CharacterSpace.Parabolic

namespace BMSZ.Theory.Langlands
open Counting.Continuation CharacterSpace Module
open scoped TensorProduct

variable {P : WallProduct} {s : Standards P} {G M J : Type} [Group G] [Group M]

namespace SmallStandards
variable {D : LocalData} (r : SmallStandards D s J M G)

/-- Pass from the evaluated standard basis to any inducing expansion.
The standard tests can be supplied by the ordinary or the staged comparisons. -/
theorem transfer_of_tests (i : r.p.target.Independent)
    (t : ∀ j, r.p.transfer (r.linear.expand (r.ev (s.linear j))) =
      r.bad.expand (P.b.irr.repr (P.b.ev (s.small j)))) (w : J →₀ ℂ) :
    r.p.transfer (r.linear.expand w) = r.bad.expand (P.b.irr.repr (r.transfer w)) := by
  have inj : Function.Injective r.bad.expand :=
    i P.U r.bad.π r.bad.member r.bad.simple r.bad.separate
  have h (j) : r.transfer (r.ev (s.linear j)) = P.b.ev (s.small j) := by
    rw [transfer, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, t,
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj),
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  obtain ⟨v, rfl⟩ := r.onto w
  let lhs := (r.p.transfer.comp r.linear.expand).comp r.ev
  let rhs := r.bad.expand.comp (P.b.irr.repr.toLinearMap.comp (r.transfer.comp r.ev))
  have q : lhs = rhs := by
    apply s.linear.ext
    intro j
    simp only [lhs, rhs, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
    exact t j
  exact LinearMap.congr_fun q v

/-- Transfer on an actual pair of inducing and induced actions, including
the singleton expansion used in the quaternionic series. -/
theorem expansion_of_tests (i : r.p.target.Independent) (hp : r.p.Formula)
    (t : ∀ j, r.p.transfer (r.linear.expand (r.ev (s.linear j))) =
      r.bad.expand (P.b.irr.repr (P.b.ev (s.small j))))
    {U : Action M} {V : Action G} (e : (U, V) ∈ r.p.models) {w : J →₀ ℂ}
    (h : r.p.source.trace U = r.linear.expand w) :
    r.p.target.trace V = r.bad.expand (P.b.irr.repr (r.transfer w)) :=
  parabolic_expansion hp r.linear r.bad e h (r.transfer_of_tests i t w)

end SmallStandards

/-- On the mixed Levi only the specified pair uses the normalized formula.
The equality on all virtual inputs follows from the tests on standards. -/
theorem Tests.actual_of_formula {e : EvaluationData s} {p : Parabolic M G}
    {b : p.target.Block P.S} (t : Tests e p b) (hp : p.Formula)
    {U : Action M} {V : Action G} (model : (U, V) ∈ p.models)
    {x : e.X} {y : P.R → ℂ} (levi : p.source.trace U = t.levi (x ⊗ₜ[ℂ] y)) :
    p.target.trace V = b.expand (P.t.irr.repr (P.wall (e.first x ⊗ₜ[ℂ] y))) := by
  have h : p.target.trace V = p.transfer (p.source.trace U) :=
    LinearMap.ext fun f ↦ hp U V model f
  rw [h, levi, t.induced]

end BMSZ.Theory.Langlands
