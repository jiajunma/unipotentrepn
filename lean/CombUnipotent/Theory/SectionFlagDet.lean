import CombUnipotent.Orbit.FlagDeterminant
import CombUnipotent.Orbit.LeviQuotient

/-! # The determinant of an orthogonal parabolic on the actual middle subquotient -/

noncomputable section

namespace BMSZ.Theory
open Module LinearMap BMSZ.ClassicalSpace BMSZ.Orbit

namespace SmoothInduction

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {P Q : Submodule ℂ V} {f : V ≃ₗ[ℂ] V}

theorem det_flag (h : P ≤ Q) (hp : ∀ x ∈ P, f x ∈ P) (hq : ∀ x ∈ Q, f x ∈ Q) :
    (f.toLinearMap.restrict hq).det = (f.toLinearMap.restrict hp).det *
      (Levi.quotientEnd (T := f.toLinearMap) hp hq).det := by
  let e := Submodule.submoduleOfEquivOfLe h
  let A := f.toLinearMap.restrict hp
  have k : P.submoduleOf Q ≤ (P.submoduleOf Q).comap (f.toLinearMap.restrict hq) :=
    fun x hx ↦ hp x hx
  have he : (f.toLinearMap.restrict hq).restrict k =
      e.symm.toLinearMap ∘ₗ A ∘ₗ e.toLinearMap := rfl
  have hd : (e.symm.toLinearMap ∘ₗ A ∘ₗ e.toLinearMap).det = A.det := det_conj A e.symm
  rw [det_eq_det_mul_det (P.submoduleOf Q) _ k,he,hd]
  rfl

theorem preserve_perp (hf : f ∈ C.isometryGroup) (hp : ∀ x ∈ P, f x ∈ P) :
    ∀ x ∈ C.B.orthogonal P, f x ∈ C.B.orthogonal P := by
  let A := f.toLinearMap.restrict hp
  have hi : Function.Injective A := fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h))
  intro x hx y hy
  obtain ⟨z,hz⟩ := injective_iff_surjective.mp hi ⟨y,hy⟩
  have he : f z = y := congrArg Subtype.val hz
  rw [← he]
  exact (hf z x).trans (hx z z.prop)

theorem det_middle (hn : C.Null P) (hf : f ∈ C.isometryGroup) (hp : ∀ x ∈ P, f x ∈ P) :
    f.toLinearMap.det = (Levi.quotientEnd (T := f.toLinearMap) hp (preserve_perp hf hp)).det := by
  let π := P.subtype.dualMap ∘ₗ (C.B.toDual C.nondegenerate).toLinearMap
  have hs : Function.Surjective π :=
    (dualMap_surjective_of_injective P.subtype_injective).comp (C.B.toDual C.nondegenerate).surjective
  have hk : ker π = C.B.orthogonal P := by
    ext x
    rw [mem_ker]
    constructor
    · intro h y hy
      rw [C.B_swap,show C.B x y = 0 from LinearMap.congr_fun h ⟨y,hy⟩,mul_zero]
    · intro hx
      apply LinearMap.ext
      intro y
      change C.B x y = 0
      rw [C.B_swap,hx y y.prop,mul_zero]
  let A := f.toLinearMap.restrict hp
  have ht := det_exact π hs hk f.toLinearMap (f.toLinearMap.restrict (preserve_perp hf hp))
    A.dualMap (fun _ ↦ rfl) (fun x ↦ LinearMap.ext (fun y ↦ hf x y))
  have hi : Function.Injective A := fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h))
  have ha : A.det ≠ 0 := fun h ↦ (range_lt_top_of_det_eq_zero h).ne
    (range_eq_top.mpr (injective_iff_surjective.mp hi))
  have hle : P ≤ C.B.orthogonal P := fun x hx y hy ↦ hn y hy x hx
  rw [det_dualMap,det_flag hle hp (preserve_perp hf hp),mul_comm] at ht
  exact mul_left_cancel₀ ha ht

end SmoothInduction

end BMSZ.Theory
