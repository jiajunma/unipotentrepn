import CombUnipotent.Howe.StepEstimate

/-!
# Positivity and sharp order on every realization

A witness to the input bound need only use one smooth dual. The
comparison of integral radicals transfers the result to any
other realization of the same integral lift.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

theorem form_iff {G : Type} [Group G] (X : Action G) :
    Unitarizable X ↔ ∃ K, UnitaryForm (fun g ↦ operators X g) K := by
  constructor
  · rintro ⟨B,hc,hp,hi⟩
    exact ⟨reversed B,reversed_unitary hc hp hi⟩
  rintro ⟨K,h⟩
  let B : Hermitian X.V := {
    B := fun x y ↦ K y x
    add := fun _ _ _ ↦ by rw [map_add]
    smul := fun _ _ _ ↦ by rw [map_smul,smul_eq_mul]
    herm := fun x y ↦ h.hermitian _ _ }
  refine ⟨B,h.continuous.comp continuous_swap,fun x _ hx ↦ ?_,
    fun g x y ↦ h.invariant g y x⟩
  rw [one_mul]
  exact h.positive x hx

namespace IntegralModel

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)

theorem compare {m' : Measure A.G} [m'.IsHaarMeasure] (D' : IntegralModel Q X m') :
    ∃ e : Action.Match D.left D'.left, ∀ z, e.f (D.projection z) = D'.projection z := by
  obtain ⟨i,_,he,hi⟩ := SchrödingerPair.integral_projections D.matrix D'.matrix D.paired D'.paired
  exact ⟨matchOfEquiv i he,hi D.projection D'.projection D.projection_class D'.projection_class⟩

variable {μ : ℝ} (a : GrowthStep S.sig A.sig μ)
include a

theorem hasOrder (h : HasOrder Q.source X μ) :
    HasOrder Q.target D.left ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim) := by
  obtain ⟨D',_,hb⟩ := exists_bound a Q m h
  obtain ⟨e,_⟩ := D.compare D'
  exact HasOrder.pull e ⟨D'.right,_,D'.pairing,D'.reduced_bound a hb⟩

theorem unitary (h : HasOrder Q.source X μ) (u : Unitarizable X) : Unitarizable D.left := by
  obtain ⟨Y,J,b,hb⟩ := h
  have ho : Overconvergent S A (operators X) J := ⟨μ,a.margins.2.2.2.1,hb⟩
  exact (form_iff D.left).mpr (SchrödingerPair.unitary_change_pairing D.matrix b D.paired
    a.margins.2.2.1 ((form_iff X).mp u) ho)

end IntegralModel

end BMSZ.Howe.SmoothTower
