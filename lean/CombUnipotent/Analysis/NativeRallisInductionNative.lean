import CombUnipotent.Analysis.NativeRallisSourceSmooth
import CombUnipotent.Analysis.NativeRallisPaper

/-! # Normalized induction on every genuine contragredient source -/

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

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

open SiegelSeed QuotientDual Symplectic

namespace SiegelCharacter
variable {ν : ℝ}

variable {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {κ : ℕ} {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)}
  {B : Pairing E H}

/-- Theorem 7.5 for the full Casselman--Wallach source category on the given chart.
Both occurrences of genuineness are vacuous for linear groups. -/
theorem theorem_7_5_contragredient {d : AG.CoverData} (hψ : Continuous ψ) (hν : hasPower u ψ ν)
    (hz : RG.sig.kind = .M → ∀ t : u.frame.native.large,
      rep RG t.val = 1 → t ≠ 1 → ψ t = -1)
    (a : Contragredient d π σ B) (hπ : Genuine AG.native.defining π)
    (hdim : UG.sig.dim = AG.sig.dim + 2*κ)
    (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
    (hμ : 2*|ν| - κ - RG.sig.kind.mult < μ) :
    let c := of_plane hψ hν hz
    (∃ L, Nonempty (ScalarSection u ψ L)) ∧
      ∀ {L} (S : ScalarSection u ψ L),
      ∃ Y, InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y ∧
        Z.IntegralData π B L Y ∧
        ∀ {L'} (T : ScalarSection u (reciprocal ψ) L'),
          (∃ p q a, Nonempty (MatrixIntegral AG.dg (coefficients π B)
            (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p q a)) ∧
          Presentation π B S T Y := by
  obtain ⟨r⟩ := RallisRange.SourceNorms.smooth_pair a hπ
  exact doubling_induction hψ hν hz r hdim hb hμ

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional
