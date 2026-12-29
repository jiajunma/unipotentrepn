import CombUnipotent.Analysis.NativeRallisExponent

/-!
# Absolute convergence in Theorem 7.5 for an arbitrary exponent

Only the signature difference and the split rank of the ambient group
enter the radial estimate. Neither the size from (7.19) nor positivity
of the residual size is needed.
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

open QuotientDual Symplectic
namespace SiegelCharacter

variable {ν : ℝ} (c : SiegelCharacter u ψ ν) {κ : ℕ}
    (hm : NativePlane.maximal RG) (hdim : UG.sig.dim = AG.sig.dim + 2*κ)
    (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')

theorem block_measurable (u : Z.Coordinates k) :
    Measurable (fun x : AG.G × RG.native.K ↦ (Z.j x.1,x.2)) := by
  let p := u.frame.native
  obtain ⟨ha,_,_⟩ := p.splitCoordinates.continuous p.space
    (p.splitCoordinates.middle p.space p.form) p.diagonal p.form
    (p.splitCoordinates.stabilizers p.hflag)
  exact (ha.measurable.comp measurable_fst).prodMk measurable_snd

include c in
theorem multiplier_measurable :
    Measurable (fun x : AG.G × RG.native.K ↦ u.frame.native.char ψ
      (u.frame.native.shift.factor (Z.j x.1) x.2)) := by
  let p := u.frame.native
  have h₁ := (p.shift.measurable continuous_subtypeVal (p.char_cont c.continuous)).comp
    (block_measurable u)
  exact h₁

theorem move_measurable (u : Z.Coordinates k) :
    Measurable (fun x : AG.G × RG.native.K ↦
      (u.frame.native.shift.action (Z.j x.1)).move x.2) := by
  have h := u.frame.native.shift.meas.comp (block_measurable u)
  exact h

set_option maxHeartbeats 600000 in
/-- Restrict the majorant of Lemma 6.7 along the first block. -/
def growthInput :
    GrowthInput AG.dg RG.dk
      (u.frame.native.view c.continuous (scalarValues S) characterValue_on
        (scalarValues_right S) T.compact)
      AG.sig UG.sig RG.sig κ ν where
  ambient := (Z.d k).signature
  dimension := hdim
  J := _
  Ξ := AG.native.profile
  Ξ' := RG.native.profile
  T := (AG.native.haar AG.dg).cartan
  coord := AG.continuous.measurable
  density := AG.sig.restrictedDensity (AG.native.haar AG.dg).subset (AG.native.haar AG.dg).pos
  source := AG.native.hc
  large := RG.native.hc
  sectionAt := u.frame.native.profile ψ
  embedding g := (u.frame.native.profile_eq c.continuous (Z.j g)).trans
    (congrArg (fun t ↦ Cutoff.spherical RG.dk (u.frame.native.profile ψ t)) (Z.section_embed k g))
  wal := (isBounded_iff (F := u.frame.native.majorant ψ)
    (μ := Cutoff.exponent RG.sig.kind RG.sig.dim ν) (NativePlane.positive_multiplicity RG.sig).le RG.native.hc).mp
    (u.frame.native.majorant_bounded c.exponent c.continuous hm)
  measurable := multiplier_measurable c
  move := move_measurable u

variable {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  {μ : ℝ} {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}

include c hm hdim in
set_option maxHeartbeats 900000 in
/-- The first conclusion of 7.5 includes control on both completed tensors. -/
theorem converges (r : SmoothPair AG π σ B)
    (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
    (hμ : 2*|ν| - κ - AG.sig.kind.mult < μ) :
    ∃ p q a, Nonempty (MatrixIntegral AG.dg (coefficients π B)
      (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p q a) := by
  have hc (x y) : Measurable fun g ↦ coefficients π B g x y := by
    change Measurable fun g ↦ B (π g x) y
    simp only [r.form]
    exact (continuous_const.inner (r.j.continuous.comp (r.strong x))).measurable
  obtain ⟨_,_,_,D⟩ := (c.growthInput hm hdim S T).data (a := ContinuousLinearMap.id ℂ L.X)
    (b := ContinuousLinearMap.id ℂ L'.X) AG.native.geometry hb hμ (fun _ _ _ ↦ rfl) hc
  exact D.integrals.1

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional
