import CombUnipotent.Annihilator.DescentCoherent
import CombUnipotent.Annihilator.Numerator

/-! # Moments from the actual standard coefficients of a coherent family
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

theorem coherent_moment [Fintype R.weyl] (z : Coh (P.system c.χ lam))
    (d : ℕ) (ν : B.Weight) (x : B.h) :
    Z.matrix P c lam z ((⇑ν : B.h → ℂ)^d) x = ∑ v, (Z.basis P c lam).b.repr z v * (v.val ν x)^d := by
  classical
  conv_lhs => rw [← (Z.basis P c lam).b.sum_repr z]
  rw [map_sum,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,matrix_verma,R.on_power]
  rfl

end BMSZ.Counting.Continuation.AV.Standards
