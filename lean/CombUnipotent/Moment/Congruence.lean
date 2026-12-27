import CombUnipotent.Moment.Grades
import CombUnipotent.Orbit.OperatorRoot

/-! # Graded isometries by a polynomial correction of a linear equivalence -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable [FiniteDimensional ℂ V] (C : Space ε d V) (D : Space ε d W)
  (f : V ≃ₗ[ℂ] W)

def ratio : Module.End ℂ V :=
  (C.B.toDual C.nd).symm.toLinearMap ∘ₗ D.B.comp f.toLinearMap f.toLinearMap

theorem ratio_apply (x y : V) : C.B (C.ratio D f x) y = D.B (f x) (f y) :=
  congrArg (fun g : Module.Dual ℂ V ↦ g y)
    ((C.B.toDual C.nd).apply_symm_apply (D.B.comp f.toLinearMap f.toLinearMap x))

theorem ratio_injective : Function.Injective (C.ratio D f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  apply f.injective
  rw [map_zero]
  apply D.nd.1
  intro z
  obtain ⟨y,rfl⟩ := f.surjective z
  rw [← ratio_apply C,h,map_zero,LinearMap.zero_apply]

theorem ratio_adjoint (x y : V) :
    C.B (C.ratio D f x) y = C.B x (C.ratio D f y) := by
  rw [ratio_apply,C.swap (C.ratio D f y) x,ratio_apply,← D.swap]

theorem ratio_grade (hf : ∀ x, D.S (f x) = f (C.S x)) (x : V) :
    C.S (C.ratio D f x) = C.ratio D f (C.S x) := by
  apply sub_eq_zero.mp
  apply C.nd.1
  intro y
  rw [map_sub,LinearMap.sub_apply,C.move,ratio_apply,ratio_apply,← hf,← hf,D.move,sub_self]

/-- The polynomial correction retains every intertwining relation whose
source operator commutes with the ratio. -/
theorem adjust_all (hf : ∀ x, D.S (f x) = f (C.S x)) :
    ∃ g : V ≃ₗ[ℂ] W, C.Isometry D g ∧
      ∀ (T : Module.End ℂ V) (U : Module.End ℂ W),
        (∀ x, U (f x) = f (T x)) → (∀ x, T (C.ratio D f x) = C.ratio D f (T x)) →
        ∀ x, U (g x) = g (T x) := by
  obtain ⟨q,hq⟩ := SquareRoot.invertible (C.ratio_injective D f)
  let A := Polynomial.aeval (C.ratio D f) q
  have hi : Function.Injective A := by
    intro x y h
    apply C.ratio_injective D f
    rw [← hq]
    exact congrArg A h
  let P := LinearEquiv.ofInjectiveEndo A hi
  have hP (x y : V) : C.B (P x) (P y) = D.B (f x) (f y) := by
    change C.B (A x) (A y) = _
    rw [← SquareRoot.eval_adjoint (C.ratio_adjoint D f) q (A x) y]
    change C.B ((A*A) x) y = _
    rw [show A*A = C.ratio D f from hq,ratio_apply]
  have keep (T : Module.End ℂ V) (U : Module.End ℂ W)
      (hu : ∀ x, U (f x) = f (T x)) (ht : ∀ x, T (C.ratio D f x) = C.ratio D f (T x))
      (x : V) : U ((P.symm.trans f) x) = (P.symm.trans f) (T x) := by
    have he (v : V) : T (P v) = P (T v) := SquareRoot.eval_commute ht q v
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hu]
    apply congrArg f
    apply P.injective
    rw [← he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  refine ⟨P.symm.trans f,⟨?_,keep C.S D.S hf (C.ratio_grade D f hf)⟩,keep⟩
  · intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← hP,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem adjust (hf : ∀ x, D.S (f x) = f (C.S x)) :
    ∃ g : V ≃ₗ[ℂ] W, C.Isometry D g := by
  obtain ⟨g,hg,_⟩ := C.adjust_all D f hf
  exact ⟨g,hg⟩

theorem classification [FiniteDimensional ℂ W] :
    (∃ f : V ≃ₗ[ℂ] W, C.Isometry D f) ↔ C.dim 1 = D.dim 1 ∧ C.dim (-1) = D.dim (-1) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨h.dim_eq 1,h.dim_eq (-1)⟩
  · rintro ⟨hp,hn⟩
    obtain ⟨g,hg⟩ := C.linear D hp hn
    exact C.adjust D g hg

end Space

end BMSZ.Moment
