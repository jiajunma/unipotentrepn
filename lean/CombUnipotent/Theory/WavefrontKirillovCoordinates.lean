import CombUnipotent.Theory.WavefrontKirillovCompact

/-! # Three independent components of the tangent map -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

abbrev TangentCoordinates (hp : Isotropic C P) (N : Module.End ℂ (middle C P)) :=
  realRadical C P × orbitTangent hp.adapted.space N × realRadical C P

def tangentSum (hp : Isotropic C P) (N : Module.End ℂ (middle C P)) (X : Module.End ℂ V) :
    TangentCoordinates hp N →ₗ[ℝ] Chart V where
  toFun p := middleOperator hp p.2.1.val + p.1.val + orbitDifferential X (compactLift C P p.2.2)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
    abel
  map_smul' a p := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul,
      LinearMap.map_smul_of_tower,smul_add,RingHom.id_apply]

variable {hp : Isotropic C P} (hN : RealElement hp.adapted.space N)
    (hx : X ∈ hp.realTranslate N) (hr : realRadical C P ≤ parabolicImage C P X)

include hN hx hr

theorem tangentSum_mem (p : TangentCoordinates hp N) : tangentSum hp N X p ∈ orbitTangent C X :=
  (orbitTangent C X).add_mem ((parabolic_tangent_le C P X) ((parabolicImage C P X).add_mem
    (middle_tangent hN hx hr p.2.1) (hr p.1.prop))) ⟨_,compactLift_real p.2.2,rfl⟩

theorem tangentSum_injective (hker : ker (orbitDifferential X) ⊓ realLie C ≤ parabolicLie C P) :
    Function.Injective (tangentSum hp N X) := by
  refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
  rintro ⟨r,u,z⟩ h
  have e : middleOperator hp u.val + r.val + orbitDifferential X (compactLift C P z) = 0 :=
    LinearMap.mem_ker.mp h
  have hz : orbitDifferential X (compactLift C P z) ∈ parabolicImage C P X := by
    rw [eq_neg_of_add_eq_zero_right e]
    exact (parabolicImage C P X).neg_mem ((parabolicImage C P X).add_mem
      (middle_tangent hN hx hr u) (hr r.prop))
  obtain rfl := compact_tangent_zero hker hz
  rw [map_zero,map_zero,add_zero] at e
  have hu := two_blocks_zero hp (middleOperator_block hp (tangent_real hN u.prop)) r.prop e
  obtain rfl : u = 0 := Subtype.ext ((middleOperator_injective hp) (hu.trans (map_zero _).symm))
  rw [Submodule.coe_zero,map_zero,zero_add] at e
  obtain rfl : r = 0 := Subtype.ext e
  exact Submodule.zero_mem _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
