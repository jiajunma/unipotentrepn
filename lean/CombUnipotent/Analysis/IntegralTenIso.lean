import CombUnipotent.Analysis.IntegralTenPrincipal

/-! # Combining the cases of the direct sum isomorphism of Lemma 7.9 -/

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
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

theorem iso (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v)
    {I : Type} [Fintype I] {L : I → Principal R} {Y : I → Principal U}
    (hc : (Fintype.card I : ℤ) = doubleFactor s)
    (hp : ∀ r, F.Induces π J v (L r) (Y r))
    (e : (∀ k, F.space k) ≃L[ℂ] (∀ r, (L r).X))
    (he : ∀ g z, e (piAct F.action g z) = piAct (fun r a ↦ (L r).τ a) g (e z)) :
    F.Combined π J v := by
  obtain ⟨a,b,ha,T,_⟩ := F.assemble h hv hπ hb hμ geo
  exact ⟨a,b,ha,Doubling.iso (τ := fun r g ↦ (L r).τ g) (t := fun r g ↦ (Y r).τ g)
    T R.native.separates hc (fun r ↦ (L r).compact) (fun r ↦ (hp r).cell)
    (fun r ↦ (hp r).cycle) e he⟩

omit [IsTopologicalAddGroup V] in
theorem Combined.equalities {F : Family A U R s xs q} (r : F.Combined π J v)
    (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    ∃ a b, (∀ k, (F.entry k).Realized π J (a k.val)) ∧ Equalities s xs q v a b := by
  obtain ⟨a,b,h₁,h₂⟩ := r
  exact ⟨a,b,h₁,h₂.equalities h hv⟩

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
