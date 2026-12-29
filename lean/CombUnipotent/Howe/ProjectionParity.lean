import CombUnipotent.Howe.ProjectionMomentum
import CombUnipotent.Howe.CompactPredecessor

/-!
# Infinite dimension in the first metaplectic row

The computation works for both possible source signs. Conjugating
momentum by the nonidentity element changes its sign. Its square
therefore induces an endomorphism of the true image of the splitting.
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

open Module

theorem momentum_range {n : ℕ} (hn : 0 < n) {E : Type}
    [AddCommGroup E] [Module ℂ E] [Nontrivial E]
    (f : Model n →ₗ[ℂ] E) (j : E →ₗ[ℂ] Model n)
    (s : Function.RightInverse j f)
    (stable : ∀ x : E, squareMomentum (j x) ∈ Set.range j) :
    ¬ FiniteDimensional ℂ E := by
  intro he
  let L : Module.End ℂ E := f.comp (squareMomentum.comp j)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  obtain ⟨y,hy⟩ := stable x
  have e : y = c • x := by
    rw [← s y,hy]
    exact hx.apply_eq_smul
  rw [e,map_smul] at hy
  have hv := momentum_no_eigen hn hy.symm
  exact hx.2 (by rw [← s x,hv,map_zero])

variable {x : ℕ} (p : Paint [x]) (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  (hd : (SourceGroup p).sig.dim = 1)
include hd

theorem line_commutes (g : (SourceGroup p).G) (u : Model Q.dim) :
    Q.sourceOperators g (squareMomentum u) = squareMomentum (Q.sourceOperators g u) := by
  by_cases h : g = 1
  · rw [h,map_one]; rfl
  have k : (SourceGroup p).sig.kind ≠ .M := by
    rw [source_kind,source_one_kind p hd]
    decide
  have r (v : Model Q.dim) : Q.sourceOperators g (momentum 1 v) =
      -momentum 1 (Q.sourceOperators g v) :=
    reflect_momentum (Q.ω.atPoint (1,g)) (Q.line_reflect hd k h) 1 v
  change Q.sourceOperators g (momentum 1 (momentum 1 u)) = momentum 1 (momentum 1 _)
  rw [r,r,map_neg,neg_neg]

theorem square_parity {u : Model Q.dim} (hu : u ∈ firstSpace p Q) :
    squareMomentum u ∈ firstSpace p Q := by
  rw [firstSpace,ite_eq_right (by omega)] at hu ⊢
  intro k
  rw [line_commutes p Q hd,← map_smul,hu k]

omit hd in
theorem first_infinite (P : Choices) (k : p.kind = .M) :
    ¬ FiniteDimensional ℂ (row_rep P p).V := by
  have d : (SourceGroup p).sig.dim = 1 := by rw [source_size,k]; rfl
  let Q₀ : SchrödingerPair (TargetGroup p) (SourceGroup p) := P (row_pair p)
  have hn : 0 < Q₀.dim := Nat.pos_of_ne_zero fun e ↦
    (Q₀.dim_zero_iff.mp e).elim (source_one_target p d) (fun h ↦ Nat.one_ne_zero (d.symm.trans h))
  have := one_row_nonzero P p
  obtain ⟨δ,_,e,j,s,hr,_⟩ := one_model p Q₀ P
  refine momentum_range hn (scalarProjection P p Q₀ δ e).toLinearMap j.toLinearMap s ?_
  intro x
  change squareMomentum (j x) ∈ Set.range j
  rw [hr]
  exact square_parity p Q₀ d (hr ▸ Set.mem_range_self x)

end BMSZ.Theory.Paper.Howe
