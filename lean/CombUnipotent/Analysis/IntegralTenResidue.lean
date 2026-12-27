import CombUnipotent.Analysis.IntegralTenIso

/-! # The lower dimensional family in the exact sequence of Lemma 7.9 -/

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

variable {I : Type} [Fintype I]

/-- The groups for the full lifts in the quotient of Lemma 7.9. -/
structure Residue (I : Type) where
  H : I → ClassicalGroup
  l : I → ℕ
  m : I → ℕ
  n : I → ℕ
  d : ∀ r, Diagram (H r) A U R (l r) (m r) (n r)
  phase : ∀ r, (d r).Phases
  kind : ∀ r, (H r).sig.kind = .Cstar
  size : ∀ r, (H r).sig.dim + 2 = xs.sum
  left : ∀ r, (d r).j = F.j
  right : ∀ r, (d r).ι = F.ι

namespace Residue
variable {F : Family A U R s xs q} (Z : F.Residue I)

abbrev space (r : I) := Full (Symplectic.source (Z.d r).ambient)

abbrev action := fullBlock (fun r ↦ (Z.d r).ambient)

abbrev lifts (π : A.G →* (E →L[ℂ] E)) (r : I) :=
  Symplectic.full (Z.d r).second (Symplectic.full (Z.d r).first π)

open Heisenberg.TensorIdentification
omit [Fintype I]

theorem margins (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hC : s = .Cstar) (k : Cases s xs) (r : I) :
    Margins (Z.H r).sig A.sig U.sig μ ∧
    (Z.H r).sig.kind.nu (Z.H r).sig.dim + (Z.H r).sig.kind.extra - U.sig.dim <
      Symplectic.corrected (Z.H r).sig A.sig μ := by
  have he : (F.S k).sig.dim = xs.sum := by
    have hd := (test_data h.part h.star_even hv k.property).1
    exact (congrArg (fun u : Signs ↦ u.1 + u.2) (F.signs k)).trans hd
  exact Margins.smaller (F.split h hv k) hμ ((F.kind k).trans hC) (Z.kind r)
    ((Z.size r).trans he.symm)

theorem splits (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hC : s = .Cstar) (k : Cases s xs) (r : I) :
    ∃ X, Splits X (Z.d r).ambient (Z.d r).first (Z.d r).second F.j F.ι := by
  have h' := ((Z.d r).normalization (Z.phase r)).tensor (Z.margins h hv hμ hC k r).1
  rwa [Z.left r,Z.right r] at h'

end Residue

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
