import CombUnipotent.Analysis.OpenCellRallisFactors
import CombUnipotent.Analysis.IntegralGoodTwist

/-! # The representation-theoretic input of Lemma 7.9 before integrating -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

attribute [local instance] StarExact.full_smul

namespace SiegelFactors

def first (s : Kind) : Characters s := ⟨0, by split <;> decide⟩

/-- The direct sum is specified by a continuous bijection. In (d) the
two maps are exact on the given Fréchet spaces. No star integral, choice
of pairing, preceding representation or induced weak cycle occurs. -/
inductive Decomposition (P : F.SiegelFactors) : Prop
  | direct
    (hs : s ≠ .Cstar)
    (e : (∀ k, F.space k) →L[ℂ] (∀ j, (P.series j).X))
    (bijective : Function.Bijective e)
    (he : ∀ g z, e (piAct F.action g z) = piAct (fun j a ↦ (P.series j).τ a) g (e z))
  | residual
    (hs : s = .Cstar)
    (Z : F.Residue (Lower xs))
    (signs : ∀ r, ((Z.H r).sig.p,(Z.H r).sig.q) = r.val)
    (f : (∀ k, F.space k) →L[ℂ] (P.series (first s)).X)
    (p : (P.series (first s)).X →L[ℂ] (∀ r, Z.space r))
    (hi : Function.Injective f)
    (hf : ∀ g u, f (piAct F.action g u) = (P.series (first s)).τ g (f u))
    (hsurj : Function.Surjective p)
    (hk : p.ker = f.range)
    (he : ∀ g w, p ((P.series (first s)).τ g w) = Z.action g (p w))

end SiegelFactors

/-- One registered Siegel comparison, with the actual signature tests,
the two allowed determinant twists and the parameters of (7.19)--(7.21). -/
structure SiegelProblem where
  A : ClassicalGroup
  U : ClassicalGroup
  R : ClassicalGroup
  s : Kind
  xs : DualPart
  q : Signs
  family : Family A U R s xs q
  setup : Setup s xs q
  supported : ∃ v, v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q
  twist : ∀ k, (family.χ k).val = if k.val.2 then Moment.determinant R.native.defining.data.rep else 1
  factors : family.SiegelFactors

def SiegelProblem.Rallis (P : SiegelProblem) : Prop := P.factors.Decomposition

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
