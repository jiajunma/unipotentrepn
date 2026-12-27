import CombUnipotent.Analysis.SymplecticTransfer
import CombUnipotent.Analysis.StarCompactCongr

/-! # Both commuting actions on the ambient full lift -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}

namespace Two
attribute [local instance] model_poly CompletedTensor.polynormable

open StarExact Heisenberg.TensorIdentification CompletedTensor
variable {X : Product l m ≃L[ℂ] Model n} {j : G →* L} {ι : Y →* L}
  (h : Splits X O B C j ι)

theorem reversed (B : Oscillator (H × G) l) (g : G) (u : H) (x : Model l) :
    source B g ((target B).act u x) = (target B).act u (source B g x) :=
  (commutes B u g x).symm

include h

theorem split_source (u : H) (z : Product l m) :
    X (StarExact.diagonal (target B).act (source C) u z) = source O u (X z) := by
  have he : X.toContinuousLinearMap.comp (StarExact.diagonal (target B).act (source C) u) =
      (source O u).comp X.toContinuousLinearMap := by
    apply CompletedTensor.ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,StarExact.diagonal,CompletedTensor.map_pure,
      ContinuousLinearMap.comp_apply]
    simpa only [map_one,one_mul] using! (h.act 1 1 u x y).symm
  exact DFunLike.congr_fun he z

theorem split_left (g : G) (z : Product l m) :
    X (map (source B g) (ContinuousLinearMap.id ℂ (Model m)) z) =
      (target O).act (j g) (X z) := by
  have he : X.toContinuousLinearMap.comp (map (source B g) (ContinuousLinearMap.id ℂ (Model m))) =
      ((target O).act (j g)).comp X.toContinuousLinearMap := by
    apply CompletedTensor.ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    simpa only [map_one,mul_one,show ((1:Y),(1:H)) = 1 from rfl,C.one] using!
      (h.act g 1 1 x y).symm
  exact DFunLike.congr_fun he z

theorem split_right (k : Y) (z : Product l m) :
    X (map (ContinuousLinearMap.id ℂ (Model l)) ((target C).act k) z) =
      (target O).act (ι k) (X z) := by
  have he : X.toContinuousLinearMap.comp
      (map (ContinuousLinearMap.id ℂ (Model l)) ((target C).act k)) =
      ((target O).act (ι k)).comp X.toContinuousLinearMap := by
    apply CompletedTensor.ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    simpa only [map_one,one_mul,show ((1:H),(1:G)) = 1 from rfl,B.one] using!
      (h.act 1 k 1 x y).symm
  exact DFunLike.congr_fun he z

end Two
end BMSZ.Analysis.Symplectic
