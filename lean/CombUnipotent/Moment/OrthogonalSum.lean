import CombUnipotent.Moment.Congruence

/-! # Orthogonal sums with their grade dimensions and isometries -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable (C : Space ε d V) (D : Space ε d W)

def sumForm : LinearMap.BilinForm ℂ (V × W) :=
  C.B.comp (LinearMap.fst ℂ V W) (LinearMap.fst ℂ V W) +
  D.B.comp (LinearMap.snd ℂ V W) (LinearMap.snd ℂ V W)

theorem sumForm_apply (x y : V × W) :
    C.sumForm D x y = C.B x.1 y.1 + D.B x.2 y.2 := rfl

theorem sumForm_nd : (C.sumForm D).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · apply C.nd.1
      intro y
      simpa [sumForm_apply] using hx (y,0)
    · apply D.nd.1
      intro y
      simpa [sumForm_apply] using hx (0,y)
  · intro x hx
    apply Prod.ext
    · apply C.nd.2
      intro y
      simpa [sumForm_apply] using hx (y,0)
    · apply D.nd.2
      intro y
      simpa [sumForm_apply] using hx (0,y)

def sum : Space ε d (V × W) where
  B := C.sumForm D
  S := C.S.prodMap D.S
  nd := C.sumForm_nd D
  swap x y := by rw [sumForm_apply,sumForm_apply,C.swap,D.swap,mul_add]
  inv x := Prod.ext (C.inv x.1) (D.inv x.2)
  mult x y := by
    simp only [sumForm_apply,prodMap_apply,C.mult,D.mult,mul_add]

theorem dim_sum [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (a : ℂ) :
    (C.sum D).dim a = C.dim a + D.dim a := by
  have he : eigenspace (C.sum D).S a = (eigenspace C.S a).prod (eigenspace D.S a) := by
    ext x
    rw [mem_eigenspace_iff,Submodule.mem_prod,mem_eigenspace_iff,mem_eigenspace_iff]
    exact Prod.ext_iff
  unfold dim
  rw [he,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod]

variable {C D} {T : Type*} [AddCommGroup T] [Module ℂ T]
  {E : Space ε d U} {F : Space ε d T} {f : V ≃ₗ[ℂ] W} {g : U ≃ₗ[ℂ] T}

theorem Isometry.sum (h : C.Isometry D f) (k : E.Isometry F g) :
    (C.sum E).Isometry (D.sum F) (f.prodCongr g) :=
  ⟨fun x y ↦ congrArg₂ (· + ·) (h.form x.1 y.1) (k.form x.2 y.2),
    fun x ↦ Prod.ext (h.grade x.1) (k.grade x.2)⟩

end Space

end BMSZ.Moment
