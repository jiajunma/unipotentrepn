import CombUnipotent.Analysis.IntegralCycleFamilyHeightRay

/-! # Polynomial bounds on the open orbit from the actual Cartan bound -/

noncomputable section

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.NativeCoordinates
open Symplectic.RadialGrowth OpenCell.Induction
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open scoped InnerProductSpace

variable {S : ClassicalGroup} (M : Metric S)

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    {π : S.G → E →L[ℂ] E}

theorem in_matrix (h : Uniform (weight S.native.coord) π) :
    OpenCell.Induction.Moderate (matrix (S := S) M.e) π := by
  intro p hp
  obtain ⟨k,r,hr,hg⟩ := h p hp
  refine ⟨S.sig.rank * k,r,hr,fun g x ↦ (hg g x).trans ?_⟩
  rw [pow_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le ((expands M).mass_le g) k) (apply_nonneg _ _)

variable {A : Stage} {X : Smooth A}

theorem conjugate (h : Uniform (weight A.native.coord) X.π) :
    Uniform (weight A.native.coord) (Bar.action X) := by
  intro p hp
  obtain ⟨k,q,hq,he⟩ := h (p.comp Bar.toBar.toLinearMap) (hp.comp Bar.toBar.continuous)
  exact ⟨k,q.comp Bar.ofBar.toLinearMap,hq.comp Bar.ofBar.continuous,
    fun g v ↦ he g (Bar.ofBar v)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.NativeCoordinates
