import CombUnipotent.Theory.GoodFibreApplication

/-! # The actual groups of defining dimension at most one -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)

include d in
theorem injective (h : S.sig.dim = 1) : Function.Injective S.det := by
  have hm : S.sig.kind ≠ .M := by
    intro e
    have := zero_dim (S := S) h.le (by simp [e])
    omega
  have formula (g : S.G) :
      (S.native.defining.data.rep g).val.toLinearMap = S.det g • LinearMap.id := by
    obtain ⟨c,e⟩ := tiny_scalar (S.dimension_eq.trans_le h.le)
      (S.native.defining.data.rep g).val.toLinearMap
    have he : S.det g = c := by
      refine (congrArg (fun f : Module.End ℂ S.V ↦ LinearMap.det f) e).trans ?_
      rw [LinearMap.det_smul,LinearMap.det_id,S.dimension_eq,h,pow_one,mul_one]
    rw [he]
    exact e
  intro x y e
  apply d.linear hm
  apply S.matrix.rep.injective
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact (formula x).trans (e ▸ (formula y).symm)

include d hd

theorem finite : Finite S.G := by
  by_cases h : S.sig.dim = 0
  · exact GoodParameter.finite d h
  have hi := injective d (by omega)
  let V : Set ℂ := {1,-1}
  have : Finite V := Set.finite_coe_iff.mpr (by simp [V])
  exact Finite.of_injective (fun g : S.G ↦
    (⟨S.det g,mul_self_eq_one_iff.mp (FinalTwist.square S g)⟩ : V))
      (fun _ _ he ↦ hi (congrArg Subtype.val he))

theorem square (g : S.G) : g * g = 1 := by
  by_cases hm : S.sig.kind = .M
  · have e := zero_dim hd (by simp [hm])
    apply d.standard.line.genuine hm _ (GoodParameter.matrix e _)
    rw [d.standard.line.mul _ (GoodParameter.compact e g) _ (GoodParameter.compact e g)]
    exact GoodParameter.square d e hm g
  by_cases h : S.sig.dim = 0
  · apply d.linear hm
    rw [GoodParameter.kernel h,map_one]
  apply injective d (by omega)
  change (FinalTwist.determinant S).val (g * g) = (FinalTwist.determinant S).val 1
  rw [map_mul,map_one]
  exact FinalTwist.square S g

theorem curve (a) (t : ℝ) : S.dirs.curve a t = 1 := by
  rw [show t = t/2 + t/2 by ring,S.add,square d hd]

theorem path (j) (t : ℝ) : (S.native.paths d.finite).line j t = 1 := by
  rw [show t = t/2 + t/2 by ring,PolynomialImage.doubles S d.finite,square d hd]

end BMSZ.Theory.GoodPrimitive
