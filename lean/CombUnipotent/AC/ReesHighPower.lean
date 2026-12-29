import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Analysis.IntegralMomentSupport

/-! # Every positive-order symbol raises the augmentation filtration
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
    [Module (Poly V) M]

theorem high_power (p : Poly V) (hp : ev 0 p = 0)
    (n : ℕ) (x : M) :
  p ^ n • x ∈ power M (point (0 : End ℂ V)).asIdeal n := by
  have hp' : p ∈ (point (0 : End ℂ V)).asIdeal := by
    change p ∈ RingHom.ker (ev (0 : End ℂ V))
    rw [RingHom.mem_ker]
    exact hp
  refine Submodule.smul_mem_smul (Ideal.pow_mem_pow hp' n) ?_
  simp

end BMSZ.AC.Rees
