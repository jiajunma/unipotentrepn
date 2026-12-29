import CombUnipotent.Annihilator.EulerComparison
import CombUnipotent.Annihilator.LeftOrder
import CombUnipotent.Annihilator.NestedProof

/-! # The left reflection at every specialization -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)

theorem Twisting.verma_action {Z : Standards R Y} {a : R.simples}
    (C : Z.Twisting a) (ν : B.Weight) :
    C.op (Z.verma ν) = (C.onVerma ν).euler := by
  rw [Z.twist_verma a C ν,C.on_standard Z.twist_additivity Z.twist_verma]

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

/-- This uses just the given simple-root complex, including at a singular
parameter. No instance asserting a simultaneous choice is required. -/
theorem left_euler_full (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    (a : R.simples) (C : Z.Twisting a) (q : Q.Q) (x : Coh (P.system c.χ lam)) :
    ((Z.basis P c lam).action (R.reflection a.val) x).val q = C.op (x.val q) := by
  let ev : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I :=
    (chart (P.invariant c lam R.centre_orbits T.invariantCharacters)).value q
  suffices ev.comp ((Z.basis P c lam).action (R.reflection a.val)) = C.op.comp ev from
    DFunLike.congr_fun this x
  apply (Z.basis P c lam).b.ext
  intro u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,StandardBasis.action,left_apply]
  change ((Z.basis P c lam).b _).val q = C.op (((Z.basis P c lam).b u).val q)
  rw [StandardBasis.value,StandardBasis.value,C.verma_action,Z.twist_verma a C]
  rfl

end Standards
end BMSZ.Counting.Continuation.AV
