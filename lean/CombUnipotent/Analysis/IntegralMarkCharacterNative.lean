import CombUnipotent.Analysis.IntegralTenCharacters
import CombUnipotent.Analysis.IntegralMarkCharacterCompact

/-! # The compact restriction formulas for both characters in the induction -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}

open BMSZ.Analysis.Symplectic

theorem factor_grade (c : C.realGroup) (hc : c.val ∈ C.compactGroup) :
    factor C c.val 0 1 = LinearMap.det (OrthogonalSum.negative C c) := by
  have hh : c.val ∈ C.complexK := ⟨hc.1.1,hc.2⟩
  let u := OrthogonalSum.negative C c
  have hp (v : C.S.eigenspace 1) : u v.val = v.val := by
    have h := Module.End.mem_eigenspace_iff.mp v.prop
    rw [one_smul] at h
    rw [OrthogonalSum.neg_apply,OrthogonalSum.plus_fixed C h,OrthogonalSum.minus_kills C h,
      map_zero,add_zero]
  have hn (v : C.S.eigenspace (-1)) : u v.val = c.val v.val := by
    have h := Module.End.mem_eigenspace_iff.mp v.prop
    rw [neg_one_smul] at h
    rw [OrthogonalSum.neg_apply,OrthogonalSum.plus_kills C h,OrthogonalSum.minus_fixed C h,zero_add]
  have hs : ∀ v ∈ C.S.eigenspace 1, u v ∈ C.S.eigenspace 1 :=
    fun v hv ↦ by rw [show u v = v from hp ⟨v,hv⟩]; exact hv
  have ht : ∀ v ∈ C.S.eigenspace (-1), u v ∈ C.S.eigenspace (-1) :=
    fun v hv ↦ by rw [show u v = c.val v from hn ⟨v,hv⟩]; exact stable hh _ v hv
  have he : u.restrict hs = LinearMap.id :=
    LinearMap.ext fun v ↦ Subtype.ext (hp v)
  have hi : u.restrict ht = (stable hh (-1)).auto.toLinearMap :=
    LinearMap.ext fun v ↦ Subtype.ext (hn v)
  rw [factor,pow_zero,pow_one,gradeDet,(stable hh (-1)).det,
    det_eq_det_restrict_mul_of_isCompl C.grading_isCompl (f := u) hs ht,he,hi,LinearMap.det_id]

theorem grade_square (hd : C.d = 1) (hg : g ∈ C.complexK)
    (ha : a = 1 ∨ a = -1) : gradeDet C g a * gradeDet C g a = 1 := by
  rw [gradeDet,(stable hg a).det]
  exact mul_self_eq_one_iff.mpr (det_form _ (C.grading_nondegenerate hd a ha)
    (fun v w ↦ (C.mem_complexK.mp hg).1 v.val w.val))

open BMSZ.Analysis.SectionTen.InductionStep

variable (S : Stage)

theorem native_compact (k : S.native.K) :
    (S.native.defining.data.rep k).val ∈ S.space.complexK := by
  have h : (S.native.defining.data.rep k).val ∈ S.space.compactGroup := k.prop
  exact ⟨h.1.1,h.2⟩

def restriction (k : S.native.K) (p q : ℕ) :=
  factor S.space (S.native.defining.data.rep k).val p q

theorem native_det (k : S.native.K) : restriction S k 1 1 = S.det k :=
  factor_det (native_compact S k)

theorem native_grade (k : S.native.K) : restriction S k 0 1 = S.negativeDet k :=
  factor_grade (C := S.space) (S.native.defining.data.rep k) k.prop

theorem native_sign (h : OrthogonalSign S) : S.space.d = 1 := by
  rw [S.native.matched.d,BMSZ.Analysis.Polar.Lie.grading]
  rcases h with h|h <;> rw [h]

theorem native_square (h : OrthogonalSign S) (k : S.native.K) (p q : ℕ) :
    restriction S k p q * restriction S k p q = 1 := by
  have hi := native_compact S k
  unfold restriction factor
  rw [mul_mul_mul_comm,← mul_pow,← mul_pow,
    grade_square (native_sign S h) hi (.inl rfl),
    grade_square (native_sign S h) hi (.inr rfl),one_pow,one_pow,one_mul]

end BMSZ.ClassicalSpace.PolarOrbit.Characters
