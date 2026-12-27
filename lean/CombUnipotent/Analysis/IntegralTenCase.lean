import CombUnipotent.Analysis.IntegralTenFamily

/-! # A comparison on the chosen input pairing at every signature -/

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

def Entry.Realized (e : Entry A) (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (a : Three) : Prop :=
  ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients (e.γ.twist π) J)
      (fun g ↦ e.B.coeff (1,g)) p q c,
    e.C.has (Symplectic.full e.B (e.γ.twist π)) a.full ∧
    e.C.has ((Symplectic.target e.B).onQuotient I) a.integral

namespace Family

variable (F : Family A U R s xs q)

def UpperBounds (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ) (v : MarkedCycle) :=
  ∀ k, (F.d k).Bounds (F.γ k) (F.C k) F.D π J μ
    (formula s xs q k.val.1 (SectionTen.source v k.val.2)) (secondMap s xs q k.val.1)

theorem at_case (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v)
    (k : Cases s xs) :
    ∃ a b, (F.entry k).Realized π J a ∧
    ∃ T : Tested A.dg R.dk R.native.K.subtype F.j F.ι F.W (coefficients π J) (F.action k) a b
        (formula s xs q k.val.1 (SectionTen.source v k.val.2))
        (secondMap s xs q k.val.1 a.integral),
      Moderate (RadialGrowth.weight U.native.coord) T.out := by
  have he : ∀ g, (F.γ k).val g = (F.χ k).val ((F.d k).j g) := by
    rw [F.left k]
    exact F.twist k
  have hι : Continuous (F.d k).ι := (F.right k).symm ▸ F.cont
  have hf : Forgets F.D F.W ((F.χ k).val.comp (F.d k).ι) := by
    rw [F.right k]
    exact F.forgets k
  obtain ⟨a,b,⟨Z,ha,_⟩,ht⟩ := (F.d k).read (F.χ k) (F.γ k) (F.phase k)
    (F.split h hv k) hπ hb hμ he (F.simple k) hι hf (geo k)
  refine ⟨a,b,⟨_,_,_,Z.I.source.step 1,ha.full,ha.integral⟩,?_⟩
  rw [F.left k,F.right k] at ht
  exact ht

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
