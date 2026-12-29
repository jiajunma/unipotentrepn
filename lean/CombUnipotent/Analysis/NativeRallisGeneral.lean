import CombUnipotent.Analysis.NativeRallisOrbit
import CombUnipotent.Analysis.NativeRallisTarget
import CombUnipotent.Analysis.NativeRallisTwistedModel

/-!
# JAMS Theorem 7.5 with the two character restrictions (7.12) and (7.13)

Every continuous inducing character with exponent (6.5) and the stipulated
genuineness is allowed. The diagonal twist enters only on the induced side.
The same induced space works for every reciprocal section model.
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

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]

open Symplectic QuotientDual StarExact StarExact.IntegralTests
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG} {Y : Sections UG}
namespace SiegelCharacter

variable {ν : ℝ} (c : SiegelCharacter u ψ ν)
  {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  (r : SmoothPair AG π σ B)
  {μ : ℝ} {κ : ℕ} (hm : NativePlane.maximal RG)
  (hdim : UG.sig.dim = AG.sig.dim + 2*κ)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : 2*|ν| - κ - AG.sig.kind.mult < μ)

include r hm hdim hb hμ

set_option maxHeartbeats 4000000 in
theorem compare (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
    (w : InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y) :
    Presentation π B S T Y := by
  obtain ⟨a,b⟩ := c.bounds
  cases w with
  | charts P P' hpr hσ hπ =>
    obtain ⟨V₁,_,hT₁,h₁⟩ := P.standard a hσ
    obtain ⟨V₂,_,hT₂,h₂⟩ := P'.standard b hπ
    let R := TargetSections.mk (TwistedModel.geometry V₁) (NativeCoordinates.in_matrix u.first r.moderate)
    let R' := TargetSections.mk (TwistedModel.geometry V₂) (NativeCoordinates.in_matrix u.first r.dualModerate)
    have wk := InfinitesimalAction.weak
      (averaged V₁.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V₁.right]) h₁)
    have wk' := InfinitesimalAction.weak
      (averaged V₂.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V₂.right]) h₂)
    exact c.open_orbit r hm hdim hb hμ S T R R' hpr hT₁ hT₂ wk wk'

/-- The small parabolic carries the small restriction times the half
modulus and the representation twisted by the diagonal restriction.
The power bound is the ordinary one, with no extra convergence margin. -/
theorem theorem_7_5_general (S : ScalarSection u ψ L) :
    ∃ Y, InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y ∧
      Z.IntegralData π B L Y ∧
      ∀ {L'} (T : ScalarSection u (reciprocal ψ) L'),
        (∃ p q a, Nonempty (MatrixIntegral AG.dg (coefficients π B)
          (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p q a)) ∧
        Presentation π B S T Y := by
  obtain ⟨Y,hY⟩ := target_exists_for (c.diagonal.twist π) (c.diagonal.twist σ) c
  obtain ⟨_,⟨T⟩⟩ := reciprocal_exists S c.continuous
  exact ⟨Y,hY,(c.compare r hm hdim hb hμ S T hY).integralData,
    fun T ↦ ⟨c.converges hm hdim S T r hb hμ,c.compare r hm hdim hb hμ S T hY⟩⟩

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional
