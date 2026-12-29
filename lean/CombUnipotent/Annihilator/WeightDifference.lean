import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.WeightCeiling

/-! # The difference from the highest weight lies in the root lattice
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem difference_lattice {D : LieData} {B : Flag D} (R : B.Roots)
    {δ μ : B.Weight} {M : Fibre D.U} (hq : R.IsSimpleQuotient (δ + R.rho) M) {x : M.V} (hx : x ∈ B.spaceAt M μ) (hn : x ≠ 0) :
  δ - μ ∈ R.rootLattice := by
  rcases hq with ⟨hsimple, v, hv, hr, hc⟩
  obtain ⟨m, hm⟩ := R.weight_le R.lowered (ν := δ + R.rho) (M := M) (v := v)
    ⟨hr, hc⟩
    (μ := μ + R.rho) (x := x) (by simpa only [add_sub_cancel_right] using hx) hn
  have hm' : δ - μ = R.total m := by
    simpa only [add_sub_add_right_eq_sub] using hm
  rw [hm']
  exact R.total_lattice m

end BMSZ.Counting.Continuation.AV.Flag.Roots
