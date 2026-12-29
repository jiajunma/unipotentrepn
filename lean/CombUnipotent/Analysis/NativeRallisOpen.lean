import CombUnipotent.Analysis.NativeRallisGeneral

/-!
# The star product for the normalized open orbit on arbitrary paired spaces

The scalar sections and their reciprocal determine the two large models.
Both small models are constructed on the same quotient chart. No cycle
or irreducibility hypotheses enter the argument.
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
open Analysis.QuotientDual Analysis.Symplectic Orbit Orbit.MYD
open Analysis.SectionTen.Moment
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {μ : ℝ} (r : SmoothPair AG π σ B) (h : Setup s xs q)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections RG} {Y : Sections UG}

namespace SiegelCharacter

theorem natural_restriction (hψ : u.frame.native.Natural ψ) :
    restriction u ψ = 1 := by
  let p := u.frame.native
  let a := p.splitCoordinates
  have hj := a.middle p.space p.form
  have hY := a.stabilizers p.hflag
  obtain ⟨hc,hm,_⟩ := a.continuous p.space hj p.diagonal p.form hY
  have hdef := (Z.d k).defining u.C₀ u.C₃ (Z.phase k)
  have ht := Z.diagonal_type u.C₀ u.C₃ p.forms p.space hj p.paper k p.quaternionic
  obtain ⟨ha,hb,hm'⟩ := Z.embeddings u.C₀ u.C₂ k p.diagonal (fun _ ↦ u.frame.injective)
  exact (hψ.power.restrictions p.forms p.space (a.isometry p.space p.form)
    hj p.form p.diagonal a.image p.size p.paper ψ hψ.continuous ht hY hdef
    ha hb hm' u.C₃.cont hc Z.cont hm).1

omit [FirstCountableTopology E] [T2Space E] [CompleteSpace E] in
theorem twist_of_natural (hψ : u.frame.native.Natural ψ)
    (π : AG.G →* (E →L[ℂ] E)) : (of_natural hψ).diagonal.twist π = π := by
  apply MonoidHom.ext
  intro g
  change (restriction u ψ) g • π g = π g
  rw [natural_restriction hψ,MonoidHom.one_apply,one_smul]

end SiegelCharacter

include h r hb hμ

theorem InducedCharts.integral (hψ : u.frame.native.Natural ψ)
    (S : ScalarSection u ψ L) (w : InducedCharts π σ u ψ Y) :
    Z.IntegralData π B L Y := by
  obtain ⟨L',⟨S'⟩⟩ := reciprocal_exists S hψ.continuous
  have split := Z.split h (Submodule.zero_mem _) k
  have hmax := (NativePlane.full_rank h (Submodule.zero_mem _) Z k).1
  have hβ := (parameter_gap split.src _ _).mpr hμ
  rw [Z.kind] at hβ
  let c := SiegelCharacter.of_natural hψ
  have hw : InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y := by
    rw [SiegelCharacter.twist_of_natural hψ,SiegelCharacter.twist_of_natural hψ]
    exact w
  exact (c.compare r hmax split.target hb hβ S S' hw).integralData

/-- Both models are computed before using any decomposition of the
principal series. -/
theorem theorem_7_5 (hψ : u.frame.native.Natural ψ) (S : ScalarSection u ψ L) :
    ∃ Y, InducedCharts π σ u ψ Y ∧ Z.IntegralData π B L Y := by
  obtain ⟨Y,hY⟩ := target_exists π σ hψ
  exact ⟨Y,hY,hY.integral r h hb hμ hψ S⟩

end BMSZ.Theory.GoodIntegral.Directional
