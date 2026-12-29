import CombUnipotent.Homogeneous.DoubleRankStatement

/-! # Complex linear extension of rank tests on the whole bundle group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

variable [FiniteDimensional ℂ V]

/-- Transfer equalities of linear maps to the complex group (4.9)
from all integral classes. The output may also be a space of cycles. -/
theorem extend_test {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (hs : AC.ClassicalCover s)
    {f g : GroupOf s ys →ₗ[ℂ] Y}
    (h : ∀ x, f (AC.Bundles.extend hs ys x) = g (AC.Bundles.extend hs ys x)) :
    f = g := by
  have hx (x : (orbitBundles s ys).K) :
      f ((1 : ℂ) ⊗ₜ[ℤ] x) = g ((1 : ℂ) ⊗ₜ[ℤ] x) := by
    have e := h (classicalOrder hs ys x)
    rwa [extend_pure,(classicalOrder hs ys).symm_apply_apply] at e
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y ha hb => rw [map_add,map_add,ha,hb]
  | tmul a x =>
    have ha : a ⊗ₜ[ℤ] x = a • ((1 : ℂ) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [ha,map_smul,map_smul,hx]

end BMSZ.Homogeneous
