import CombUnipotent.Howe.PrescribedForm
import CombUnipotent.Analysis.NativeRallisPaper

/-!
# Normalized induction with the prescribed Hilbert coefficient

Use the given source Hilbert space in the matrix integral and
presentation of Theorem 7.5. The chart and character tests remain
those of the fixed Siegel parabolic.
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
open SiegelSeed QuotientDual Symplectic
open BMSZ.Howe.Prescribed

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ} {ν : ℝ}
  {E V : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  {μ : ℝ} {κ : ℕ} {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (V →L[ℂ] V)}
  {B : Pairing E V} {d : AG.CoverData} (a : Contragredient d π σ B)
  {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {j : E →L[ℂ] Q} (hi : Function.Injective j) (hd : DenseRange j)
  (hc : RallisRange.SourceNorms.ExactCost π (OpenCell.Closure.normA j))

namespace SiegelCharacter

theorem theorem_7_5_prescribed (hψ : Continuous ψ) (hν : hasPower u ψ ν)
    (hz : RG.sig.kind = .M → ∀ t : u.frame.native.large,
      rep RG t.val = 1 → t ≠ 1 → ψ t = -1)
    (hg : Genuine AG.native.defining π) (hdim : UG.sig.dim = AG.sig.dim + 2*κ)
    (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
    (hμ : 2*|ν| - κ - RG.sig.kind.mult < μ) :
    let c := of_plane hψ hν hz
    let J := realized j (Howe.Prescribed.dual a hi hd hc)
    (∃ L, Nonempty (ScalarSection u ψ L)) ∧
      ∀ {L} (S : ScalarSection u ψ L),
      ∃ Y, InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y ∧
        Z.IntegralData π J L Y ∧
        ∀ {L'} (T : ScalarSection u (reciprocal ψ) L'),
          (∃ p q r, Nonempty (MatrixIntegral AG.dg (coefficients π J)
            (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p q r)) ∧
          Presentation π J S T Y := by
  rw [realized_eq]
  exact doubling_induction hψ hν hz (Howe.Prescribed.pair a hi hd hc hg) hdim hb hμ

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional
