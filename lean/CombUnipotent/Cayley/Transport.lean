import CombUnipotent.Cayley.Coincidence
import CombUnipotent.Moment.FixedShape
import CombUnipotent.Orbit.FormClassification

/-! # Transport of both nilpotent representatives by a simultaneous isometry -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W} {f : V ≃ₗ[ℂ] W}

theorem anti {A B : Module.End ℂ V} (hf : CartanIso C D f)
    (h : ∀ x, C.L (A x) = -B (C.L x)) (y : W) :
    D.L (f.conj A y) = -f.conj B (D.L y) := by
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [hf.cartan,LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
    f.symm_apply_apply,f.symm_apply_apply,hf.cartan,h,map_neg]

def transport (hf : CartanIso C D f) : Normal D where
  H := f.conj t.H
  E := f.conj t.E
  F := f.conj t.F
  ef := by
    simpa only [map_sub,map_mul] using! congrArg (f.conjAlgEquiv ℂ) t.ef
  he := by
    simpa only [map_sub,map_mul,map_smul] using! congrArg (f.conjAlgEquiv ℂ) t.he
  hf := by
    simpa only [map_sub,map_mul,map_smul] using! congrArg (f.conjAlgEquiv ℂ) t.hf
  h := (Conjugate.of_preserves hf.toPreserves _).realElement t.h
  e := (Conjugate.of_preserves hf.toPreserves _).realElement t.e
  f := (Conjugate.of_preserves hf.toPreserves _).realElement t.f
  lh := anti hf t.lh
  le := anti hf t.le
  lf := anti hf t.lf

theorem transport_X (hf : CartanIso C D f) : (t.transport hf).X = f.conj t.X := by
  rw [X,X,odd,odd,map_add,map_add,map_smul,map_smul]
  rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem transport_E (hf : CartanIso C D f) (l : ℕ) :
    t.e.read l = (t.transport hf).e.read l :=
  (Conjugate.of_preserves hf.toPreserves t.E).read _ _ l

theorem transport_reads (hf : CartanIso C D f) {E : SYD} (h : Moment.Signed.Reads C t.X E) :
    Moment.Signed.Reads D (t.transport hf).X E := by
  apply h.transport (f := f) t.minus (t.transport hf).minus
  · intro x
    rw [transport_X,LinearEquiv.conj_apply_apply,f.symm_apply_apply]
  · intro x
    simp only [S,LinearMap.smul_apply,hf.cartan,hf.dot,map_smul]

end Normal

end BMSZ.Cayley
