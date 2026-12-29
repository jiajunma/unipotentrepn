import CombUnipotent.Howe.ProjectionPBW
import CombUnipotent.Howe.CenterSeries

/-!
# The lower estimate over the actual central equations

Use a bound for all proper two-sided quotients satisfying specified
central equations. There is no assumption about primitivity after
forgetting the compact operators. The comparison with the invariant
character is stated through the given algebra map.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {ys : DualPart} (p : Paint ys)

abbrev matrixEnvelope :=
  UniversalEnvelopingAlgebra ℂ (matrixLie (groupAt p.kind p.sign).space)

/-- The dimension input in issue 386 on the complex skew matrices. -/
def quotientLower (J : Set (matrixEnvelope p)) : Prop :=
  ∀ U : TwoSidedIdeal (matrixEnvelope p), U ≠ ⊤ → J ⊆ U →
    traceDimension p (stratum p) ≤
    AV.DualSpace.dim ((AV.enveloping (matrixLie (groupAt p.kind p.sign).space)).variety U)

def centralEquations {Z : Type} (z : centerAt (atCover p) Z)
    (e : rowAlgebra p →ₐ[ℂ] matrixEnvelope p) : Set (matrixEnvelope p) :=
  Set.range fun k ↦ e (z.incl k) - algebraMap ℂ _ (z.character ys k)

open ClassicalSpace ClassicalSpace.PolarOrbit
variable {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  {t : (groupAt p.kind p.sign).G →* (E →L[ℂ] E)} {v : MarkedCycle}
  {s : Cover (ClassicalLift.Points (groupAt p.kind p.sign)) (groupAt p.kind p.sign).space}
  {M : HC s X} {j : X →ₗ[ℂ] E}
  (r : RealizesFinite (atCover p) t M j)

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

include r

theorem finite_nontrivial [Nontrivial E] (h : (paintCycles p).has t v) : Nontrivial X := by
  by_contra! w
  have a := h.1.2.1
  have := a.poly
  have := a.separated
  obtain ⟨F,g,_⟩ := h.1.2.2
  have hd := Fock.dense_alg g a.strong a.average
  have hz : Fock.alg F = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : x ∈ LinearMap.range j := by
      rw [r.image]
      exact (g.exhausts x).mpr (Fock.mem_alg.mp hx)
    obtain ⟨y,rfl⟩ := hx'
    rw [Subsingleton.elim y 0,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  exact hx (by simpa [hz] using hd x)

theorem lower_visible [Nontrivial E] (l : M.FiniteLength) (h : (paintCycles p).has t v)
    {J : Set (matrixEnvelope p)} (lo : quotientLower p J) (a : J ⊆ M.fibre.ann) : v ≠ 0 := by
  have hx : Nontrivial X := finite_nontrivial p r h
  have : Nontrivial M.fibre.V := hx
  exact compact_visible p r l h (lo _ (Annihilator.proper M.fibre.d) a)

theorem finite_equations {Z : Type} (z : centerAt (atCover p) Z)
    (e : rowAlgebra p →ₐ[ℂ] matrixEnvelope p) {δ : rowAlgebra p →ₐ[ℂ] Module.End ℂ E}
    (a : ∀ u x, j (M.fibre.d (e u) x) = δ u (j x))
    (c : Infinitesimal δ z.incl (z.character ys)) :
    centralEquations p z e ⊆ M.fibre.ann := by
  rintro _ ⟨k,rfl⟩
  apply Annihilator.mem.mpr
  intro x
  rw [map_sub,AlgHom.commutes,LinearMap.sub_apply,sub_eq_zero]
  apply r.injective
  rw [a,c]
  exact (map_smul j _ _).symm

end BMSZ.Theory.Paper.Howe
