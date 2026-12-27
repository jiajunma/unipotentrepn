import CombUnipotent.Theory.MixedParameterLinearShift

/-! # Extending the kernel and transporting the nilpotent operator -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {T : Module.End ℂ V} {xs ys : DualPart}

theorem move_columns (t : HasColumns T xs)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hw : finrank ℂ W = xs.sum) :
    ∃ X : Module.End ℂ W, HasColumns X xs := by
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ (t.size.symm.trans hw.symm)
  refine ⟨e.conj T,(Jordan.similar_iff t).mp ⟨e,fun x ↦ ?_⟩⟩
  rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]

omit [FiniteDimensional ℂ V] in
theorem padded (T : Module.End ℂ V) (a : ℕ) :
    ∃ j : V →ₗ[ℂ] (ker T × (Fin a → ℂ)), Function.Injective (j.prod T) := by
  obtain ⟨u,he⟩ := LinearMap.exists_extend (LinearMap.id : ker T →ₗ[ℂ] ker T)
  refine ⟨u.prod 0,ker_eq_bot.mp (ker_eq_bot'.mpr ?_)⟩
  intro x hx
  have hx' : T x = 0 := congrArg Prod.snd hx
  have hu' : u x = 0 := congrArg Prod.fst (congrArg Prod.fst hx)
  have hh : u x = ⟨x,hx'⟩ := LinearMap.congr_fun he ⟨x,hx'⟩
  exact congrArg Subtype.val (hh.symm.trans hu')

end Segment

end BMSZ.Theory.MixedParameter
