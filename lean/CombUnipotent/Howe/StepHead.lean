import CombUnipotent.Howe.StepPositive

/-!
# The simple positive head for an integral step

The covering character descends through the actual projection.
The zero cases are retained throughout.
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

namespace IntegralModel

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)

theorem genuine : Genuine S.native.defining (operators D.left) := by
  have := D.paired.left.poly
  intro h g hg hn y
  obtain ⟨z,rfl⟩ := D.projection_onto y
  have hz : full Q.ω (operators X) g z = -z := full_genuine Q X h g hg hn z
  exact (D.projection_equivariant g z).symm.trans
    ((congrArg D.projection hz).trans (map_neg D.projection z))

theorem prior_nonzero (hn : Nontrivial D.left.V) : Nontrivial X.V := by
  obtain ⟨y,hy⟩ := exists_ne (0 : D.left.V)
  obtain ⟨v,rfl⟩ := D.matrix.form.ker.mkQ_surjective y
  by_contra! h
  have := D.dual.left.separated
  have h₀ : D.matrix.form.ker.mkQL = 0 := by
    apply CompletedTensor.ext
    intro x u
    rw [show x = 0 from Subsingleton.elim _ _]
    change D.matrix.form.ker.mkQL (CompletedTensor.pure 0 u) = 0
    rw [map_zero,LinearMap.zero_apply,map_zero]
  exact hy (DFunLike.congr_fun h₀ v)

theorem simple (s : X.Simple) (u : Unitarizable D.left)
    (hn : Nontrivial D.left.V) : D.left.Simple := by
  have := D.paired.left.poly
  have := s.1
  exact positive_simple (X := Q.fullObject (operators X)) (Y := D.left) (d := Q.target)
    (Q.full_casselmanWallach D.paired.left)
    (Q.full_kernel D.paired.left s.2) D.quotient u hn

theorem simple_iff {μ : ℝ} (a : GrowthStep S.sig A.sig μ) (h : HasOrder Q.source X μ)
    (u : Unitarizable X) (s : Nontrivial X.V → X.Simple) :
    D.left.Simple ↔ Nontrivial D.left.V :=
  ⟨fun t ↦ t.1,fun hn ↦ D.simple (s (D.prior_nonzero hn)) (D.unitary a h u) hn⟩

theorem difference_le : differences Q.ω (operators X) ≤ D.matrix.form.ker := by
  intro z hz
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (D.projection_class z).symm.trans
    ((congrArg D.projection ((Submodule.Quotient.mk_eq_zero _).mpr hz)).trans (map_zero _))

theorem injective_iff :
    Function.Injective D.projection ↔ D.matrix.form.ker = differences Q.ω (operators X) := by
  constructor
  · intro h
    refine le_antisymm ?_ D.difference_le
    intro z hz
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply h
    erw [map_zero,D.projection_class]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hz
  intro e
  apply (injective_iff_map_eq_zero D.projection).mpr
  intro z hz
  obtain ⟨w,rfl⟩ := (differences Q.ω (operators X)).mkQ_surjective z
  rw [D.projection_class] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mpr (e ▸ (Submodule.Quotient.mk_eq_zero _).mp hz)

end IntegralModel

end BMSZ.Howe.SmoothTower
