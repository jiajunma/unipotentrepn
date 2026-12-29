import CombUnipotent.Howe.PrescribedEstimate
import CombUnipotent.Analysis.NativeRallisSourceRiesz
import CombUnipotent.Analysis.NativeRallisSourceDensity

/-!
# The unique smooth dual in the specified Hilbert completion

Both embeddings are dense in the same completion. No initial
continuity estimate on the pairing for this norm is needed.
-/

noncomputable section
namespace BMSZ.Howe.Prescribed
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Analysis.SectionTen.HarishChandra
open Theta Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace ComplexConjugate
open Analysis.OpenCell.Closure

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {B : Pairing E V}
  (b : Contragredient d π σ B) {j : E →L[ℂ] Q}
  (hi : Function.Injective j) (hd : DenseRange j) (hc : ExactCost π (normA j))

include hd in
omit [IsUniformAddGroup E] [IsUniformAddGroup V] [CompleteSpace Q] in
theorem unique {u v : V →L⋆[ℂ] Q}
    (hu : ∀ x y, B x y = ⟪u y,j x⟫_ℂ) (hv : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) :
    u = v := by
  ext y
  apply ext_inner_right ℂ
  intro z
  refine hd.induction_on z ?_ (fun x ↦ (hu x y).symm.trans (hv x y))
  exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)

include b hi hd hc

theorem exists_unique : ∃! v : V →L⋆[ℂ] Q, ∀ x y, B x y = ⟪v y,j x⟫_ℂ := by
  have hs (x : E) (h : normA j x = 0) : x = 0 :=
    hi ((norm_eq_zero.mp (show ‖j x‖ = 0 from h)).trans (map_zero _).symm)
  obtain ⟨q,hq,h⟩ := estimate d j.continuous.norm (normA_form j) hs hc b
  obtain ⟨v,hv⟩ := riesz_pair hi hd hq (B := B) h
  exact ⟨v,hv,fun _ hu ↦ unique hd hu hv⟩

def dual : V →L⋆[ℂ] Q := (exists_unique b hi hd hc).exists.choose

theorem form (x : E) (y : V) : B x y = ⟪dual b hi hd hc y,j x⟫_ℂ :=
  (exists_unique b hi hd hc).exists.choose_spec x y

theorem dual_eq {v : V →L⋆[ℂ] Q} (h : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) :
    dual b hi hd hc = v :=
  unique hd (form b hi hd hc) h

theorem injective : Function.Injective (dual b hi hd hc) :=
  Moderate.right_injective b (form b hi hd hc)

theorem dense : DenseRange (dual b hi hd hc) := by
  have := b.left.poly
  have := b.left.count
  have he := b.left.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at he
  exact dual_dense (form b hi hd hc) hd b hc

theorem topologies :
    SmoothTopology (⇑π ∘ A.native.K.subtype) {t | Direction t} (normA j) ∧
    SmoothTopology (⇑σ ∘ A.native.K.subtype) {t | Direction t} (normD (dual b hi hd hc)) :=
  ⟨Moderate.left_topology b (form b hi hd hc) hc,
    Moderate.right_topology b (form b hi hd hc) hd hc⟩

end BMSZ.Howe.Prescribed
