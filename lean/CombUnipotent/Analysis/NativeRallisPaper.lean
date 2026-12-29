import CombUnipotent.Analysis.NativeRallisGeneral
import CombUnipotent.Theory.SiegelSplit
import CombUnipotent.Theory.SiegelDistributionBridge

/-!
# Statements in terms of the stabilizer, the determinant and the deck action

Use the complex maximal isotropic plane of the paper. Its determinant is the
one in (6.5). The full split rank follows from the frame, and the sign test
on the kernel is required precisely for the metaplectic ambient group.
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
  {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

open SiegelSeed QuotientDual Symplectic

namespace SiegelCharacter
variable {ν : ℝ}

theorem on_plane (u : Z.Coordinates k) :
    NativePlane.maximal RG ∧
      ∀ g : RG.G, g ∈ u.frame.native.large ↔
        Keeps (nativeFrame u.frame.native).X (rep RG g) := by
  have hs : SiegelSeed.Split RG.space := split_iff_frame.mpr ⟨nativeFrame u.frame.native⟩
  have he := (split_iff_no_zero_weights RG.native.matched).mp hs
  have hb := RG.sig.weight_bound
  unfold NativePlane.maximal
  unfold Signature.zeroWeights at he
  exact ⟨by omega,u.frame.native.parabolic⟩

/-- The absolute character in (6.5) on the complex subspace itself. -/
def hasPower (u : Z.Coordinates k) (ψ : u.frame.native.large →* ℂ) (ν : ℝ) : Prop :=
  ∀ t : u.frame.native.large,
    ‖ψ t‖ = ‖((nativeFrame u.frame.native).block (keeps u.frame.native t)).det‖ ^ ν

theorem exponent_iff :
    u.frame.native.forms.HasExponent u.frame.native.space
        (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
        u.frame.native.diagonal u.frame.native.paper ψ ν ↔ hasPower u ψ ν := by
  unfold Diagonal.Forms.HasExponent hasPower
  apply forall_congr'
  intro t
  rw [SiegelDistribution.block,u.frame.native.siegel_block]
  rfl

theorem metaplectic (u : Z.Coordinates k) : RG.sig.kind = .M ↔ s = .B := by
  have e : AG.sig.kind = s.dual := by rw [(Z.d k).src,Z.kind]
  rcases (Z.d k).signature.kinds with ⟨hr,ha,_⟩|⟨hr,_⟩
  · unfold ActualExtension.orth at hr ha
    rw [e] at ha
    cases h : s <;> simp [Kind.dual,h] at ha ⊢ <;> rcases hr with hr|hr <;> simp [hr]
  · rw [hr,e]
    cases s <;> simp [Kind.dual]

theorem of_plane (hψ : Continuous ψ) (hν : hasPower u ψ ν)
    (hz : RG.sig.kind = .M → ∀ t : u.frame.native.large,
      rep RG t.val = 1 → t ≠ 1 → ψ t = -1) : SiegelCharacter u ψ ν :=
  ⟨hψ,exponent_iff.mpr hν,fun h ↦ hz ((metaplectic u).mpr h)⟩

theorem principal_bound (hψ : Continuous ψ) (hν : hasPower u ψ ν) :
    (∃ L L', Nonempty (ScalarSection u ψ L) ∧
      Nonempty (ScalarSection u (reciprocal ψ) L')) ∧
    ∃ Ψ : Coord RG.sig.rank → ℝ,
      IsBounded RG.sig.kind.mult (RG.sig.kind.mult - 2 * |ν| - RG.sig.dim / (2 : ℝ))
        RG.native.profile Ψ ∧ (∀ g, 0 < Ψ (RG.native.coord g)) ∧
      ∀ {L L'} (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
        (g : RG.G) (x : L.X) (y : L'.X),
        ‖Cutoff.pairing RG.dk (S.compact (L.τ g x)) (T.compact y)‖ ≤
          Ψ (RG.native.coord g) * ‖S.compact x‖ * ‖T.compact y‖ :=
  lemma_6_7 (exponent_iff.mpr hν) hψ (on_plane u).1

variable {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {κ : ℕ} {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)}
  {B : Pairing E H}

/-- The smooth-pair version of Theorem 7.5 on every specified chart (7.9).
The bound uses the type of the doubled group. -/
theorem doubling_induction (hψ : Continuous ψ) (hν : hasPower u ψ ν)
    (hz : RG.sig.kind = .M → ∀ t : u.frame.native.large,
      rep RG t.val = 1 → t ≠ 1 → ψ t = -1)
    (r : SmoothPair AG π σ B)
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
  intro c
  rw [(Z.d k).signature.mult] at hμ
  exact ⟨normalized_exists u ψ hψ,
    fun S ↦ c.theorem_7_5_general r (on_plane u).1 hdim hb hμ S⟩

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional
