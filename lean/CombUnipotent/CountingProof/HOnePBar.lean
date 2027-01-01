import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePInduct
import CombUnipotent.CountingProof.HOnePAct
import CombUnipotent.CountingProof.HOnePActInv
import CombUnipotent.CountingProof.HOnePLeftUnit
import CombUnipotent.CountingProof.HOneBarZero
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneBarScale
import CombUnipotent.CountingProof.HOneBarLeft
import CombUnipotent.CountingProof.HOneBarOne

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The semilinear bar preserves the product. -/
theorem bar_product (f g : Regular W) :
    bar cs (product cs f g) = product cs (bar cs f) (bar cs g) := by
  refine regular_induction cs (fun f' =>
    bar cs (product cs f' g) = product cs (bar cs f') (bar cs g))
    ?_ ?_ ?_ ?_ ?_ f
  · simp only [map_zero, bar_zero cs, LinearMap.zero_apply]
  · rw [one_product cs g, bar_one cs, one_product cs (bar cs g)]
  · intro f₁ f₂ hf₁ hf₂
    simp only [map_add, LinearMap.add_apply, bar_add cs, hf₁, hf₂]
  · intro c f' hf'
    simp only [map_smul, LinearMap.smul_apply, bar_smul cs, hf']
  · intro i f' hf'
    rw [product_actLeft cs i f' g,
      bar_left cs i (product cs f' g), hf',
      bar_left cs i f',
      product_leftInv cs i (bar cs f') (bar cs g)]

end BMSZ.Counting.Hecke
