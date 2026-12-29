import CombUnipotent.Howe.SobolevRows
import CombUnipotent.Analysis.NativeRallisGeneral

/-!
# The normalized induction comparison for unitary sources

Under the block hypotheses of Theorem 7.5 the Casselman–Wallach
pairing and invariant positive form supply the two smooth Hilbert
structures. The diagonal and smaller character restrictions remain
those of (7.12) and (7.13).
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Symplectic QuotientDual StarExact StarExact.IntegralTests

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E V : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections RG} {ν : ℝ} (c : SiegelCharacter u ψ ν)
  {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (V →L[ℂ] V)} {B : Pairing E V}
  {d : AG.CoverData} (a : Contragredient d π σ B) (hg : Genuine AG.native.defining π)
  {F : Form E} (hF : UnitaryForm (fun g ↦ π g) F)
  {μ : ℝ} {κ : ℕ} (hm : NativePlane.maximal RG)
  (hdim : UG.sig.dim = AG.sig.dim + 2*κ)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : 2*|ν| - κ - AG.sig.kind.mult < μ)

include a hg hF hm hdim hb hμ

namespace SiegelCharacter

theorem theorem_7_5_unitary (S : ScalarSection u ψ L) :
    ∃ Y, InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y ∧
      Z.IntegralData π B L Y ∧
      ∀ {L'} (T : ScalarSection u (reciprocal ψ) L'),
        (∃ p q r, Nonempty (MatrixIntegral AG.dg (coefficients π B)
          (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p q r)) ∧
        Presentation π B S T Y :=
  c.theorem_7_5_general (Howe.Sobolev.smoothPair a hF hF.space hg) hm hdim hb hμ S

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional
