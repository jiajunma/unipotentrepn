import CombUnipotent.Theory.GoodIntegralJetCauchy

/-! # The vector and scalar compact-open seminorms agree -/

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

namespace SmoothSection
variable {M} (h : SmoothSection M)
  {K : Type} [TopologicalSpace K] [CompactSpace K] (P : Probe M K)
  [IsUniformAddGroup E] [T2Space E] [PolynormableSpace ℂ W]
  [FirstCountableTopology W] [CompleteSpace W]
  (hr : ∀ g y, M.b g y = y * g) (a : VectorDerivatives M)

include hr in
theorem agree (ds : List (Axis H)) (l : E →L[ℂ] ℂ) (w : W) (y : H) :
    jet ds (sample M w l) y = l (M.fib.ev y (a.word ds w)) := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    have hv := a.value d (a.word ds w) y l
    simp only [M.rightW,hr] at hv
    rw [jet]
    simp only [ih]
    exact hv.deriv

include hr in
theorem equal : h.norm P = P.norm a := by
  have hb : BddAbove (Set.range fun k ↦
      P.p.comp ((M.fib.ev (P.base k)).comp (a.word P.directions)).toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro w
    exact (isCompact_range (P.hp.comp (P.values (a.word P.directions w)))).bddAbove
  apply le_antisymm
  · intro w
    rw [norm,Seminorm.iSup_apply (h.bounded P)]
    apply Real.iSup_le _ (apply_nonneg _ _)
    rintro ⟨k,l⟩
    change ‖jet P.directions (sample M w l.ev) (P.base k)‖ ≤ _
    rw [agree hr a]
    exact (l.bound _).trans ((le_ciSup hb k) w)
  · intro w
    rw [Probe.norm,Seminorm.iSup_apply hb]
    apply Real.iSup_le _ (apply_nonneg _ _)
    intro k
    change P.p (M.fib.ev (P.base k) (a.word P.directions w)) ≤ _
    obtain ⟨l,hl⟩ := norming P.p P.hp (M.fib.ev (P.base k) (a.word P.directions w))
    rw [← hl,← agree hr a]
    exact (le_ciSup (h.bounded P) (k,l)) w

end SmoothSection
end Directional.Profile

end BMSZ.Theory.GoodIntegral
