import CombUnipotent.Orbit.Rebase

/-! # Reading the same signed orbit after changing classical coordinates -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {e : V ≃ₗ[ℂ] W}
  {X : Module.End ℂ V} {Y : Module.End ℂ W}

/-- Isometric intertwining over the real form. -/
structure Conjugate (C : ClassicalSpace V) (D : ClassicalSpace W)
    (X : Module.End ℂ V) (Y : Module.End ℂ W) (e : V ≃ₗ[ℂ] W) : Prop extends Preserves C D e where
  act : ∀ x, Y (e x) = e (X x)

namespace Conjugate

theorem of_preserves (h : Preserves C D e) (X : Module.End ℂ V) :
    Conjugate C D X (e.conj X) e :=
  ⟨h,fun x ↦ by change e (X (e.symm (e x))) = _; rw [e.symm_apply_apply]⟩


theorem symm (h : Conjugate C D X Y e) : Conjugate D C Y X e.symm := by
  refine ⟨h.toPreserves.symm,fun y ↦ ?_⟩
  apply e.injective
  rw [← h.act,e.apply_symm_apply,e.apply_symm_apply]

theorem realElement (h : Conjugate C D X Y e) (hx : RealElement C X) : RealElement D Y := by
  constructor
  · intro x y
    obtain ⟨v,rfl⟩ := e.surjective x
    obtain ⟨w,rfl⟩ := e.surjective y
    rw [h.act,h.act,h.form,h.form]
    exact hx.skew v w
  · rintro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [h.act,h.real,h.real,h.act,hx.real]

theorem power (h : Conjugate C D X Y e) (n : ℕ) (x : V) :
    (Y^n) (e x) = e ((X^n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,h.act]

theorem nilpotent (h : Conjugate C D X Y e) {n : ℕ} (hx : X^n = 0) : Y^n = 0 := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [h.power,hx]

theorem primitive_eq (h : Conjugate C D X Y e) (n : ℕ) (x y : V) :
    primitive D Y n (e x) (e y) = primitive C X n x y := by
  rw [primitive,primitive,h.power,h.real,h.form,h.dot]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem index_le (h : Conjugate C D X Y e) (hx : RealElement C X) (hy : RealElement D Y)
    (n : ℕ) (δ : ℝ) :
    (hx.form n).index δ (ker (X^(n+1))) ≤ (hy.form n).index δ (ker (Y^(n+1))) := by
  apply Hermitian.monotone δ e.toLinearMap
  · intro x hx
    exact mem_ker.mpr ((h.power _ _).trans (by rw [mem_ker.mp hx,map_zero]))
  · intro x _
    exact congrArg Complex.re (h.primitive_eq n x x).symm

theorem pair (h : Conjugate C D X Y e) (hx : RealElement C X) (hy : RealElement D Y)
    (n : ℕ) : hx.pair n = hy.pair n :=
  Prod.ext (le_antisymm (h.index_le hx hy n 1) (h.symm.index_le hy hx n 1))
    (le_antisymm (h.index_le hx hy n (-1)) (h.symm.index_le hy hx n (-1)))

theorem readFrom (h : Conjugate C D X Y e) (hx : RealElement C X) (hy : RealElement D Y)
    (n l : ℕ) : hx.readFrom n l = hy.readFrom n l := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih => rw [RealElement.readFrom,RealElement.readFrom,h.pair hx hy,ih]

theorem read (h : Conjugate C D X Y e) (hx : RealElement C X) (hy : RealElement D Y)
    (l : ℕ) : hx.read l = hy.read l := h.readFrom hx hy 0 l

end Conjugate
end BMSZ.Orbit
