import CombUnipotent.Analysis.IntegralTenMember
import CombUnipotent.Analysis.IntegralTenAssociated

/-! # The quotient cycle from the full cycle by exactness -/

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
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
variable {X V : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : ℕ} {B : Oscillator (G × H) l} {π : H →* (X →L[ℂ] X)}
  {C : Associated.{0} G} {d : MarkedCycle}

/-- The smooth-to-algebraic and algebraic-to-geometric inequalities
apply before taking any integral quotient. -/
def Upper (C : Associated.{0} G) (B : Oscillator (G × H) l) (π : H →* (X →L[ℂ] X))
    (d : MarkedCycle) : Prop :=
  ∃ v w, C.has (Symplectic.full B π) v ∧ v ≤ w ∧ w ≤ d

variable [MeasurableSpace H] {dh : Measure H}
  {p : Seminorm ℂ (CompletedTensor X (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))}
  {b : ℝ} {Φ : H → Pairing X V}

/-- Full and integral cycles are read on the actions that enter the test. -/
structure Reading (C : Associated.{0} G) (B : Oscillator (G × H) l)
    (I : MatrixIntegral dh Φ (fun h ↦ B.coeff (1,h)) p q b)
    (π : H →* (X →L[ℂ] X)) (a : Three) (d : MarkedCycle) : Prop where
  full : C.has (Symplectic.full B π) a.full
  integral : C.has ((Symplectic.target B).onQuotient I) a.integral
  upper : Symplectic.Geometry B I π a d

theorem Upper.project (h : Upper C B π d)
    (I : MatrixIntegral dh Φ (fun h ↦ B.coeff (1,h)) p q b) (hp : Projects B I π) :
    ∃ a, Reading C B I π a d := by
  obtain ⟨v,w,hv,hw,hd⟩ := h
  have : IsClosed (I.form.ker : Set (CompletedTensor X (Model l))) :=
    Pairing.closed_kernel I.continuous_form
  obtain ⟨f,hf,ho,_,he⟩ := hp
  obtain ⟨u,r,hu,hr,eq⟩ := C.exact (r := (Symplectic.target B).onQuotient I)
    hv f ho hf.surjective he
  refine ⟨⟨r,v,w⟩,hv,hr,C.effective hr,?_,hw,hd⟩
  exact fun _ _ _ _ ↦ ⟨u,C.effective hu,eq.trans (add_comm u r)⟩

theorem Upper.integrate [MeasurableMul H] [dh.IsMulRightInvariant]
    {J : Pairing X V} (h : Upper C B π d)
    (I : MatrixIntegral dh (coefficients π J) (fun h ↦ B.coeff (1,h)) p q b) :
    ∃ a, Reading C B I π a d :=
  h.project I (project_input B I)

/-- Forgetting the grading after a character twist. -/
def Forgets (C : Associated.{0} G) (W : WeakAC.{0} G) (χ : G →* ℂ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]
    {π : G →* (X →L[ℂ] X)} {v}, C.has π v → W.has (StarExact.weighted χ (fun g ↦ π g)) (forget v)

end InductionStep

end BMSZ.Analysis.SectionTen
