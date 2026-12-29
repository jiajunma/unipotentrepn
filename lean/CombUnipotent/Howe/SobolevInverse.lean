import CombUnipotent.Howe.SobolevGeneration
import CombUnipotent.Howe.DualConjugate

/-!
# The original pairing in one Hilbert space

Realize the prescribed smooth dual in the reverse direction, so
the second map into the common Hilbert space is conjugate linear.
Its norm is the norm of a genuine invariant form on the dual.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Theory Theory.InducedUnitary Theory.WavefrontRow.Incidence
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable {A : ClassicalGroup} {d : A.CoverData} {E V : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  (a : Contragredient d π σ J) {H : Form E} (u : UnitaryForm (fun g ↦ π g) H)

include a u in
theorem inverse_realization :
    ∃ e : V →L⋆[ℂ] E, Function.Bijective e ∧ (∀ x y, J x y = H (e y) x) ∧
      ∀ g y, e (σ g y) = π g (e y) := by
  have := a.left.poly
  have := a.left.separated
  have := a.right.poly
  have := a.right.separated
  have b : Contragredient d (operators (Germs.action π)) (operators (Germs.action σ))
      (show Pairing (Germs.action π).V (Germs.action σ).V from J) := a
  have h : UnitaryForm (fun g ↦ operators (Germs.action π) g)
      (show Form (Germs.action π).V from H) := u
  let i : Bar E ≃L[ℂ] V := b.barEquiv h
  let e : V →L⋆[ℂ] E := Bar.ofBar.comp i.symm.toContinuousLinearMap
  refine ⟨e,⟨fun y z hy ↦ ?_,fun x ↦ ?_⟩,fun x y ↦ ?_,fun g y ↦ ?_⟩
  · exact i.symm.injective (congrArg Bar.toBar hy)
  · refine ⟨i (Bar.toBar x),?_⟩
    exact congrArg Bar.ofBar (i.symm_apply_apply (Bar.toBar x))
  · exact (congrArg (J x) (i.apply_symm_apply y).symm).trans (b.barEquiv_pair h x (i.symm y))
  · have hi : i (conjugateAction π g (i.symm y)) = σ g (i (i.symm y)) :=
      b.barEquiv_action h g (i.symm y)
    rw [i.apply_symm_apply] at hi
    exact congrArg Bar.ofBar (i.symm_apply_eq.mpr hi.symm)

def reverseForm (J : Pairing E V) (e : V →L⋆[ℂ] E) : Form V :=
  J.comp e.toLinearMap

variable (e : V →L⋆[ℂ] E) (he : Function.Bijective e)
  (hp : ∀ x y, J x y = H (e y) x) (hi : ∀ g y, e (σ g y) = π g (e y))

include a u he hp hi in
theorem reverse_unitary : UnitaryForm (fun g ↦ σ g) (reverseForm J e) where
  continuous := a.pairing.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  hermitian x y := by
    change conj (J (e y) x) = J (e x) y
    rw [hp,hp,u.hermitian]
  positive x hx := by
    change 0 < (J (e x) x).re
    rw [hp]
    exact u.positive _ (fun h ↦ hx (he.1 (h.trans (map_zero e).symm)))
  invariant g x y := by
    change J (e (σ g x)) (σ g y) = J (e x) y
    rw [hp,hp,hi,hi,u.invariant]

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup V] in
include hp in
theorem reverse_norm (j : UnitaryForm.Space H) (v : UnitaryForm.Space (reverseForm J e))
    (y : V) : ‖v.embed y‖ = ‖j.embed (e y)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [v.norm,j.norm]
  exact congrArg Complex.re (hp (e y) y)

end BMSZ.Howe.Sobolev
