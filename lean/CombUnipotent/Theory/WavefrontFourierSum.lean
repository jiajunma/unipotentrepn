import CombUnipotent.Theory.WavefrontFourierCartan

/-! # Orthogonality and uniqueness in the real Witt decomposition -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem radical_lie {x : Chart V} (hx : x ∈ realRadical C P) : x ∈ realLie C :=
  ⟨hx.1.1,hx.2⟩

theorem transverse_zero {x y z : Chart V} (hx : x ∈ realBlocks hp)
    (hy : y ∈ realRadical C P) (hz : z ∈ realRadical C P)
    (he : x + y + cartanOnChart C z = 0) : z = 0 := by
  by_contra h
  have hn := cartan_negative (radical_lie hz) h
  have e := congrArg (fun a ↦ tracePhase a z) he
  simp only [map_add,LinearMap.add_apply,trace_zero_block hp hx hz,
    trace_zero_radical hy hz,zero_add,map_zero,LinearMap.zero_apply] at e
  exact hn.ne e

theorem two_blocks_zero {x y : Chart V} (hx : x ∈ realBlocks hp)
    (hy : y ∈ realRadical C P) (he : x + y = 0) : x = 0 := by
  by_contra h
  have hn := cartan_negative (C := C) (x := x) hx.1 h
  have e := congrArg (tracePhase (cartanOnChart C x)) he
  rw [map_add,trace_zero_block hp (cartan_block hp hx) hy,add_zero,map_zero] at e
  exact hn.ne e

abbrev WittVariables := realBlocks hp × realRadical C P × realRadical C P

def wittSum : WittVariables hp →ₗ[ℝ] realLie C where
  toFun p := ⟨p.1.val + p.2.1.val + cartanOnChart C p.2.2.val,
    (realLie C).add_mem ((realLie C).add_mem p.1.prop.1 (radical_lie p.2.1.prop))
      (cartan_real (radical_lie p.2.2.prop))⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
    abel
  map_smul' a p := by
    apply Subtype.ext
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul,
      smul_add,RingHom.id_apply]

theorem wittSum_injective : Function.Injective (wittSum hp) := by
  refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ h
  have e : x + y + cartanOnChart C z = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp h)
  obtain rfl := transverse_zero hp hx hy hz e
  rw [map_zero,add_zero] at e
  obtain rfl := two_blocks_zero hp hx hy e
  rw [zero_add] at e
  subst y
  exact Submodule.zero_mem _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
