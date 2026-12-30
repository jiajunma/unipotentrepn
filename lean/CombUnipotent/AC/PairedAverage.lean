import CombUnipotent.AC.PairedRotation

/-! # An invariant lift in the very same Weyl piece -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe ClassicalSpace Analysis.SectionTen.Moment Fock
open ClassicalSpace.PolarOrbit OrbitFibre Howe.CenterImage
open scoped Classical

variable {V W D : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W}
  [Ring D] [Algebra ℂ D] [Nontrivial D] (a : CCR (P.homB Q) D)
  (hd : P.IsHoweDual Q) (full : a.algebra = ⊤)

include hd full in
/-- Average before taking the quotient. All isometries, including the
other orthogonal component, are in the orbit used in this average. -/
theorem average_lift {T : Type} [AddCommGroup T] [Module ℂ T] (p : D →ₗ[ℂ] T)
    (n : ℕ) (x : D) (hx : x ∈ a.piece n) (hf : FixedClass a (rotations V Q) p x) :
    ∃ y ∈ a.piece n, y ∈ a.fixed (rotations V Q) ∧ p y = p x := by
  obtain ⟨y,hy,hi⟩ := (rotate_regular a hd full x).average
  refine ⟨y,?_,?_,?_⟩
  · apply (Submodule.Quotient.mk_eq_zero (a.piece n)).mp
    apply Fock.dual_ext
    intro φ
    apply hy (φ.comp (a.piece n).mkQ)
    intro g
    exact congrArg φ ((Submodule.Quotient.mk_eq_zero _).mpr
      (a.map_piece a (rotate a hd full g) (post V g) (rotate_gen a hd full g) hx))
  · rintro _ ⟨g,rfl⟩ f he
    apply hi g f.toLinearMap
    intro k
    have e : f.comp (rotate a hd full k) = rotate a hd full (g*k) := by
      apply a.gen_ext full
      intro v
      rw [AlgHom.comp_apply,rotate_gen,he,rotate_gen,post_mul]
    exact DFunLike.congr_fun e x
  · apply Fock.dual_ext
    intro φ
    exact hy (φ.comp p) _ fun g ↦ congrArg φ
      (hf (post V g) ⟨g,rfl⟩ _ (rotate_gen a hd full g))

end BMSZ.AC.IdealTransfer
