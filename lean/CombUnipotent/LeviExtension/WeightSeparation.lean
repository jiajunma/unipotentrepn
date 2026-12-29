import CombUnipotent.LeviExtension.WeightOnKernel
import CombUnipotent.LeviExtension.SmallerDisjoint
import CombUnipotent.Analysis.IntegralTenResidual

/-! # Separation at the open points in the smaller quaternionic case -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment.Cycle.Stabilizer.FamilyBounds OrbitFibre

variable {U : ClassicalGroup} (d : U.CoverData) (xs : DualPart)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {r : U.G →* (Y →L[ℂ] Y)} {a : SYD.Cycle}

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : U.G → X →L[ℂ] X}
open StarExact StarExact.IntegralTests MeasureTheory Topology
open BMSZ.Orbit.MYD _root_.ILS _root_.ACResult

variable {s : Kind} {q : Signs}
  {J : Type} [Fintype J] {Z : J → Type}
  [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)] [∀ j, TopologicalSpace (Z j)]
  [∀ j, IsTopologicalAddGroup (Z j)] {σ : ∀ j, U.G → Z j →L[ℂ] Z j}

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
universe v₁ v₂ v₃ v₄

/-- In the smaller quaternionic case the measured subspace accounts
for the full open weight of any good filtration on the middle term. -/
theorem weight_separation
    (h : Setup s xs q) (hC : s = .Cstar)
    (hl : ∀ j, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} (U.native.paths d.finite)
      U.native.K.subtype xs.sum (σ j))
    (hs : ∀ j x, Continuous fun k ↦ σ j (U.native.K.subtype k)⁻¹ x)
    (ha : ∀ j, Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) (σ j) {κ | Continuous κ})
    (hd : ∀ j, SeparatingDual ℂ (Z j))
    (hx : (Weak.actual d (doubledOrbit s xs (q.1+q.2))).has t a)
    (hg : InductionStep.Genuine U.native.defining r)
    (hr : ∀ y, Continuous fun g ↦ r g y)
    {G : Layers U.V Y} (hG : Layers.Good (U.native.paths d.finite) U.native.K.subtype r G)
    (hen : ThirdQuotient t r (piAct σ))
    {W : Type} [CommRing W] (w : SYD.Point → W) :
    orbit_weight w a =
      fibre_weight (Moment.Cycle.orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) w G.Gr := by
  obtain ⟨p,he,hi,hex,hq,_,hE,L,hL,_,hℓ⟩ := hen
  have : SeparatingDual ℂ (Cokernel p) := separating_quotient (S := p.range) hi.isClosed_range
  have : IsClosed (p.range : Set Y) := hi.isClosed_range
  have : T2Space (Cokernel p) := inferInstanceAs (T2Space (Y ⧸ p.range))
  refine weight_on_kernel d _ hx hg hr hi.injective he (q := p.range.mkQL)
    (v := cokAction he) hq hE (fun x ↦ (hex _).mpr ⟨x,rfl⟩)
    (fun y hy _ ↦ (hex y).mp hy) hG ?_ w
  intro H hH O j hj
  exact smaller_disjoint h hC hl hs ha hd hH hL hℓ (O.column j hj)

end BMSZ.Theory.LeviExtension
