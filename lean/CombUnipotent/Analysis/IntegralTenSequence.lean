import CombUnipotent.Analysis.IntegralTenResidue

/-! # The comparison using the residual full lifts in Lemma 7.9 -/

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
attribute [local instance] StarExact.full_smul

theorem exact_sequence (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v)
    {I : Type} [Fintype I] (Z : F.Residue I)
    {L : Principal R} {Y : Principal U}
    {f : (∀ k, F.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    {O : Type} [Fintype O] {P : Paths U.V U.G O}
    (hC : s = .Cstar) (k : Cases s xs)
    (hp : F.Induces π J v L Y)
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct F.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hcycle :
      ((∀ (M : Submodule ℂ Y.X), IsClosed (M : Set Y.X) →
        ∀ h : ∀ g y, y ∈ M → Y.τ g y ∈ M, SchwartzGenerated U.dg
          (RadialGrowth.weight U.native.coord) U.native.K.subtype (restricted Y.τ M h)) ∧
         F.W.Visible P U.native.K.subtype (doubledOrbit s xs (q.1+q.2))) ∨
       ∃ Q₀ : OrbitRanks U.V (doubledOrbit s xs (q.1+q.2)), F.W.Filtered P U.native.K.subtype Q₀)
    (hl : ∀ r, Smaller.{_,_,_,_,_,0,0,0,0} P U.native.K.subtype xs.sum (Z.lifts π r)) :
    F.Combined π J v := by
  have := A.right
  have := U.σfinite
  obtain ⟨a,b,ha,T,hm⟩ := F.assemble h hv hπ hb hμ geo
  refine ⟨a,b,ha,?_⟩
  exact Doubling.residual (H := fun r ↦ (Z.H r).G) (l := Z.l) (m := Z.m) (n := Z.n)
    (B := fun r ↦ (Z.d r).first) (C := fun r ↦ (Z.d r).second) (O := fun r ↦ (Z.d r).ambient)
    (f := f) (p := p) (dD := U.dg) (dk' := U.dk) (i' := U.native.K.subtype) (P := P)
    T hC (Z.splits h hv hμ hC k) R.native.separates L.compact hp.cell hi hf hsurj ho hk he
    continuous_subtypeVal Y.compact hm hcycle hl hp.cycle

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
