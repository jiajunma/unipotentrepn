import CombUnipotent.Analysis.IntegralTenSequence

/-! # The two inputs to the comparison in Lemma 7.9 -/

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
attribute [local instance] StarExact.full_smul

/-- The Siegel principal series and the ambient isomorphism or exact sequence. -/
inductive PrincipalData (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (v : MarkedCycle) : Prop
  | direct
    {I : Type} [Fintype I] {L : I → Principal R} {Y : I → Principal U}
    (hc : (Fintype.card I : ℤ) = doubleFactor s)
    (hp : ∀ r, F.Induces π J v (L r) (Y r))
    (e : (∀ k, F.space k) ≃L[ℂ] (∀ r, (L r).X))
    (he : ∀ g z, e (piAct F.action g z) = piAct (fun r a ↦ (L r).τ a) g (e z))
  | residual
    {I : Type} [Fintype I] (Z : F.Residue I)
    {L : Principal R} {Y : Principal U}
    {f : (∀ k, F.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    {O : Type} [Fintype O] {P : Paths U.V U.G O}
    (hC : s = .Cstar)
    (hp : F.Induces π J v L Y)
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct F.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hg : ∀ (M : Submodule ℂ Y.X), IsClosed (M : Set Y.X) →
      ∀ h : ∀ g y, y ∈ M → Y.τ g y ∈ M, SchwartzGenerated U.dg
        (RadialGrowth.weight U.native.coord) U.native.K.subtype (restricted Y.τ M h))
    (hw : F.W.Visible P U.native.K.subtype (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ r, Smaller.{_,_,_,_,_,0,0,0,0} P U.native.K.subtype xs.sum (Z.lifts π r))

  | filtered
    {I : Type} [Fintype I] (Z : F.Residue I)
    {L : Principal R} {Y : Principal U}
    {f : (∀ k, F.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    {O : Type} [Fintype O] {P : Paths U.V U.G O}
    (hC : s = .Cstar)
    (hp : F.Induces π J v L Y)
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct F.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    {Q₀ : OrbitRanks U.V (doubledOrbit s xs (q.1+q.2))}
    (hA : F.W.Filtered P U.native.K.subtype Q₀)
    (hl : ∀ r, Smaller.{_,_,_,_,_,0,0,0,0} P U.native.K.subtype xs.sum (Z.lifts π r))

theorem combine (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v)
    (k : Cases s xs) (hd : F.PrincipalData π J v) :
    F.Combined π J v := by
  cases hd with
  | direct hc hp e he => exact F.iso h hv hπ hb hμ geo hc hp e he
  | residual Z hC hp hi hf hsurj ho hk he hg hw hl =>
    exact F.exact_sequence h hv hπ hb hμ geo Z hC k hp hi hf hsurj ho hk he (Or.inl ⟨hg,hw⟩) hl
  | filtered Z hC hp hi hf hsurj ho hk he hA hl =>
    exact F.exact_sequence h hv hπ hb hμ geo Z hC k hp hi hf hsurj ho hk he (Or.inr ⟨_,hA⟩) hl

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
