import CombUnipotent.Annihilator.Rotate
import CombUnipotent.Annihilator.FirstDegree

/-! # A nonzero pairing at the first degree before orbit theory -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

open Flag.Roots

/-- Pair a family with a function by point evaluation of its Verma action. -/
def pointPairing (x : B.h) :
    (rightAction P c lam).IntertwiningMap (integralPolys R lam).dual where
  toLinearMap :=
      { toFun := fun z ↦ (LinearMap.proj (R := ℂ) (φ := fun _ : B.h ↦ ℂ) x).comp (Z.matrix P c lam z)
        map_add' := by
          intro a b
          rw [map_add]
          rfl
        map_smul' := by
          intro a b
          rw [map_smul]
          rfl }
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro p
    change Z.matrix P c lam (rightAction P c lam g z) p x =
      Z.matrix P c lam z (R.onCartan g.val⁻¹ p) x
    rw [Z.matrix_right,mul_apply_eq_comp]

theorem detects_order (u : R.weyl) : Z.detected P c lam u (Z.order P c lam u) := by
  obtain ⟨ν,hν⟩ := (Z.first P c lam u).2
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hν
  exact ⟨Z.pointPairing P c lam x,_,Z.double_self P c lam u,_,
    Powers.pure (μ := ν) Submodule.mem_top _,hx⟩

theorem rotated_witness (u : R.weyl) {S : Submodule ℂ (B.h → ℂ)}
    (h : Z.occursIn P c lam u S) :
    ∃ v, Z.below P c lam u v ∧ ∃ p ∈ S, Z.rotate P c lam v p ≠ 0 := by
  obtain ⟨f,v,hv,p,hp,he⟩ := Z.witness P c lam u h
  refine ⟨v,hv,p,hp,fun e ↦ he ?_⟩
  rw [Z.pair_simple P c lam f,e,map_zero]

end Standards
end BMSZ.Counting.Continuation.AV
