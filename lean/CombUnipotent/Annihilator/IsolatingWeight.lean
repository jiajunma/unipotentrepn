import CombUnipotent.Annihilator.ExtremeBound
import CombUnipotent.Annihilator.CentreReduction
import CombUnipotent.Annihilator.Extremal

/-! # A unique contributing tensor weight at any dominant target -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}



variable {R : B.Roots} {Q : R.Lattice}

namespace Tensors
open Flag.Roots
variable (T : Tensors Q) (c : Central R)

theorem isolating : T.Isolating c := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  intro lam q p hr hd hn
  obtain ⟨f,hf,hb⟩ := R.extreme_bound T (p-q)
  refine ⟨f,hf,fun β hβ he ↦ ?_⟩
  obtain ⟨w,hw⟩ := (R.centre_orbits c _ _).mp he.symm
  obtain ⟨hm,hle⟩ := hb β hβ
  have hδ : (p-q : Q.Q).val = (lam + p.val) - (lam + q.val) := by
    rw [add_sub_add_left_eq_sub]
    rfl
  have hx : β.val = w.val (lam+p.val) - (lam+q.val) := by
    rw [hw,add_sub_cancel_left]
  rw [hδ,hx] at hm hle
  have hu : w ∈ R.integralGroup (lam+q.val) := by
    rw [Flag.Roots.integral_eq Q lam q,← Flag.Roots.integral_eq Q lam p]
    apply R.root_geometry.root_stabilizer
    rwa [show w.val (lam+p.val) - (lam+q.val) - ((lam+p.val) - (lam+q.val)) =
        w.val (lam+p.val) - (lam+p.val) by abel] at hm
  have hi : (lam + p.val) - (lam + q.val) ∈ R.weightGroup := hδ ▸ Q.integral (p-q).prop
  have heq : w.val (lam+p.val) = lam+p.val := by
    by_contra hne
    exact (R.nearest hi hr hd hn w hu hne).not_ge hle
  exact Subtype.ext (hx.trans ((congrArg (· - (lam+q.val)) heq).trans hδ.symm))

end Tensors
end BMSZ.Counting.Continuation.AV
