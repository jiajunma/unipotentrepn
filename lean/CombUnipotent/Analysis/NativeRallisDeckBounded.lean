import CombUnipotent.Analysis.NativeRallisDeckImage

/-! # A canonical genuine cycle for an orbit-bounded smooth source -/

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

include c h f

theorem class_of_bound (hg : InductionStep.Genuine A.native.defining π) :
    ∃! v, (assignment d xs).has π v := by
  have ha := Weak.compact_admits c.strong
  have hv : Cycle.Valid (shared A) (compact d.standard.line) xs f.compact := by
    refine Cycle.valid_iff.mpr ⟨Polarized.graded_noetherian f,⟨n,h⟩,?_⟩
    exact graded_extension f (Weak.real_shared d) ha (A.native.paths_linear d.finite)
      (Weak.adjoint d c.strong) (Weak.factors d hg)
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ ↦ (assignment d xs).unique)
  exact ⟨_,c.strong,ha,F,f,hv,rfl⟩

theorem projected_class :
    ∃! v, (assignment d xs).has (action d π) v := by
  have : CompleteSpace (space π) := (closed d π).isComplete.completeSpace_coe
  obtain ⟨G,g,_,_,_,he⟩ := projected_image d c f h
  exact class_of_bound d (smooth d π c) g he (genuine d π)

omit f h in
theorem projected_of_ranks {v : Orbit.SYD.Cycle} (a : ranked d xs (⇑π) v) :
    ∃! w, (assignment d xs).has (action d π) w := by
  obtain ⟨G,g,n,hn,_⟩ := a
  exact projected_class d c g (xs := xs) hn

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
