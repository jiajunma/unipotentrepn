import CombUnipotent.Analysis.IntegralTenCase

/-! # Simultaneous integration for every real form and determinant twist -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open Symplectic.Two ActualMargins
namespace ClassicalGroup

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

namespace Family

variable (F : Family A U R s xs q)

private def extend (a : Cases s xs → Three) (i : Signs × Bool) : Three :=
  if hi : i ∈ tests s xs.sum then a ⟨i,hi⟩ else ⟨0,0,0⟩

private theorem extend_coe (a : Cases s xs → Three) (k : Cases s xs) :
    extend a k.val = a k := dite_eq_left k.property

theorem assemble (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v) :
    ∃ a b, (∀ k, (F.entry k).Realized π J (a k.val)) ∧
    ∃ T : Tests A.dg R.dk R.native.K.subtype F.j F.ι F.W (coefficients π J) F.action q v a b,
      Moderate (RadialGrowth.weight U.native.coord) (piAct fun k ↦ (T k).out) := by
  choose a b ha ht using F.at_case h hv hπ hb hμ geo
  refine ⟨extend a,extend b,fun k ↦ ?_,?_⟩
  · rw [extend_coe]
    exact ha k
  refine Tests.assemble U.native.coord (fun k y ↦ (F.χ k).val (F.ι y))
    (fun k _ ↦ (F.χ k).unit _) ?_
  intro k
  rw [extend_coe,extend_coe]
  obtain ⟨T,hT⟩ := ht k
  exact ⟨T,fun _ ↦ hT⟩

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
