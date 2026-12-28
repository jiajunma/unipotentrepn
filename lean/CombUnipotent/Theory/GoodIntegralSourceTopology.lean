import CombUnipotent.Theory.GoodIntegralSourcePolar

/-! # The compact-open topology read from scalar values -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional.Profile

variable {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
open scoped ContDiff
open BoundedContinuousFunction

variable {G H E F : Type} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

variable {K I : Type} [TopologicalSpace K]

/-- The value of a compact-open seminorm. The scalar derivative is taken
in the ambient group and the test functionals range over the polar. -/
def supValue (P : Probe M K) (w : W) : ℝ :=
  ⨆ i : K × Polar P.p, ‖jet P.directions (sample M w i.2.ev) (P.base i.1)‖

def CompactOpen (probes : I → Probe M K) : Prop :=
  ∃ p : SeminormFamily ℂ W I, WithSeminorms p ∧ ∀ i w, p i w = supValue M (probes i) w

variable {M} [CompactSpace K] {probes : I → Probe M K}

theorem supValue_eq (h : SmoothSection M) (P : Probe M K) (w : W) :
    h.norm P w = supValue M P w := by
  unfold SmoothSection.norm
  rw [Seminorm.coe_iSup_eq (h.bounded P),iSup_apply]
  rfl

theorem compactOpen_iff (h : SmoothSection M) :
    CompactOpen M probes ↔ WithSeminorms (fun i ↦ h.norm (probes i)) := by
  constructor
  · rintro ⟨p,hp,he⟩
    have e : p = fun i ↦ h.norm (probes i) :=
      funext fun i ↦ Seminorm.ext fun w ↦ (he i w).trans (supValue_eq h _ _).symm
    rwa [← e]
  · intro ht
    exact ⟨_,ht,fun i w ↦ supValue_eq h (probes i) w⟩

end Directional.Profile

end BMSZ.Theory.GoodIntegral
