import CombUnipotent.Analysis.NativeRallisDeckMeasured

/-! # The orbit ideal and the genuine quotient filtration -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two OpenCell OpenCell.Compact Filter Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical Fibres

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Deck.uniform_sub Deck.count_sub

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [FirstCountableTopology E] [T2Space E] [CompleteSpace E] [PolynormableSpace ℂ E]
  {π : A.G →* (E →L[ℂ] E)} (c : CasselmanWallach d π)
  {F : Layers A.V E} (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F)
  {xs : DualPart} {n : ℕ} (h : power F.Gr (Polarized.output A.space xs) n = ⊥)

include c h

theorem projected_image :
    ∃ (G : Layers A.V (space π))
      (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑(action d π)) G)
      (p : F.Gr →ₗ[Poly A.V] G.Gr),
      Function.Surjective p ∧ (∀ k x, p (f.compact k x) = g.compact k (p x)) ∧
        power G.Gr (Polarized.output A.space xs) n = ⊥ := by
  have ha := Weak.compact_admits c.strong
  have := ha.dual
  have : SeparatingDual ℂ (space π) := separating (X := space π)
  obtain ⟨G,g,p,hp,he⟩ := f.equivariant_image (r := ⇑(action d π)) ha.strong ha.average
    (project π) (fun y ↦ ⟨_,retract d π y⟩) (project_intertwines d π)
  refine ⟨G,g,p,hp,he,?_⟩
  have e := congrArg (Submodule.map p) h
  rwa [power,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hp,
    Submodule.map_bot] at e

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
