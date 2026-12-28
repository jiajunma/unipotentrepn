import CombUnipotent.Theory.WavefrontKirillovMiddle
import CombUnipotent.MYD.MixedACFlag

/-! # The parabolic action on the middle quotient -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {hp : Isotropic C P} {M : Module.End ℂ (middle C P)}
  (hN : RealElement hp.adapted.space N) (hx : X ∈ hp.realTranslate N)

include hN hx

theorem commutator_translate (ha : RealElement C T) (ht : ∀ v ∈ P, T v ∈ P)
    (hm : RealElement hp.adapted.space M)
    (hq : ∀ v : middle C P, T v - (M v).val ∈ P) :
    T * X - X * T ∈ hp.realTranslate (M * N - N * M) := by
  obtain ⟨hr,hu,hv⟩ := (hp.realTranslate_iff hN).mp hx
  apply (hp.realTranslate_iff (bracket_real hm hN)).mpr
  refine ⟨bracket_real ha hr,fun v h ↦ ?_,fun v ↦ ?_⟩
  · rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,hu _ h,map_zero,
      hu _ (ht v h),sub_zero]
  have hl := P.add_mem (ht _ (hv v)) (hq (N v))
  rw [map_sub,sub_add_sub_cancel] at hl
  have hh := hu _ (hq v)
  rw [map_sub,sub_eq_zero] at hh
  have h := P.sub_mem hl (hv (M v))
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,Submodule.coe_sub,hh]
  convert h using 1
  abel

theorem commutator_mid (ha : RealElement C T) (ht : ∀ v ∈ P, T v ∈ P) :
    ∃ M : Module.End ℂ (middle C P), RealElement hp.adapted.space M ∧
      T * X - X * T ∈ hp.realTranslate (M * N - N * M) := by
  have hm := BMSZ.Construction.MixedAC.mid_real hp ha ht
  exact ⟨_,hm,commutator_translate hN hx ha ht hm (hp.mid_mod ha.skew ht)⟩

theorem commutator_middle (hm : RealElement hp.adapted.space M) :
    hp.diagonal 0 M * X - X * hp.diagonal 0 M ∈ hp.realTranslate (M * N - N * M) := by
  refine commutator_translate hN hx (hp.diagonal_real hm) (hp.diagonal_stable 0 M) hm ?_
  intro v
  rw [hp.diagonal_middle,sub_self]
  exact P.zero_mem

end BMSZ.Theory.WavefrontRow.Incidence.Germs
