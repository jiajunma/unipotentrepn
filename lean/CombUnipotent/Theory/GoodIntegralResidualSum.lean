import CombUnipotent.Theory.GoodIntegralResidualRank
import CombUnipotent.Analysis.IntegralTenSmaller

/-! # The simultaneous support bound over all lower signatures -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

variable {I : Type} [Fintype I]

open StarExact StarExact.IntegralTests
variable {U : ClassicalGroup} {a : U.CoverData} {ys : DualPart}
  {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
  {r : ∀ i, U.G → X i →L[ℂ] X i}

theorem sum (h : ∀ i, Controlled a ys (r i)) : Controlled a ys (piAct r) := by
  choose F g hg using h
  refine ⟨_,Layers.Good.sum g,fun T hT ↦ ?_⟩
  by_contra hn
  have hh (i : I) : Moment.point T ∉ Module.support (Poly U.V) (F i).Gr :=
    fun hi ↦ hn (hg i T hi)
  obtain ⟨x,hx⟩ := Module.mem_support_iff'.mp hT
  choose r hr hz using fun i ↦ Module.notMem_support_iff'.mp (hh i) (Layers.split F x i)
  refine hx (∏ i, r i) (fun hi ↦ ?_) ?_
  · obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hr i hi
  apply Layers.split_injective F
  rw [map_smul,map_zero]
  funext i
  change (∏ j, r j) • (Layers.split F x i) = 0
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_smul,hz,smul_zero]

end BMSZ.Theory.GoodIntegral.Residual
