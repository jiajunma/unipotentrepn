import CombUnipotent.Analysis.OscillatorIntertwiner

/-!
# The spectrum of the defining Hom action
-/

noncomputable section
namespace BMSZ.Analysis.Weights
open Module

variable {I J U : Type*} [Fintype I] [Fintype J] [Fintype U]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {a : I → ℝ} {b : J → ℝ} {n m l c z z' : ℕ} {t : Coord n} {r : Coord m} {w : Coord l}

def hom (g : V ≃ₗ[ℂ] V) (h : W ≃ₗ[ℂ] W) (X : V →ₗ[ℂ] W) : V →ₗ[ℂ] W :=
  h.toLinearMap.comp (X.comp g.symm.toLinearMap)

theorem matrix_eq [DecidableEq I] (B : Basis I ℂ V) (g : V ≃ₗ[ℂ] V)
    (h : ∀ i, g (B i) = (a i : ℂ) • B i) :
    LinearMap.toMatrix B B g.toLinearMap = Matrix.diagonal (fun i ↦ (a i : ℂ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.diagonal_apply]
  change B.repr (g (B j)) i = _
  rw [h,map_smul,B.repr_self,smul_apply,Finsupp.single_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

omit [Fintype I] in
theorem inverse_eq (B : Basis I ℂ V) (g : V ≃ₗ[ℂ] V)
    (s : Spectrum c z t a) (h : ∀ i, g (B i) = (a i : ℂ) • B i) (i : I) :
    g.symm (B i) = (((a i)⁻¹ : ℝ) : ℂ) • B i := by
  apply g.injective
  rw [g.apply_symm_apply,map_smul,h,smul_smul,Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (s.positive i).ne'),one_smul]

def readHom [DecidableEq I] (B : Basis I ℂ V) (C : Basis J ℂ W) :
    (V →ₗ[ℂ] W) ≃ₗ[ℂ] (I × J → ℂ) :=
  (LinearMap.toMatrix B C).trans <| (Matrix.ofLinearEquiv ℂ).symm.trans <|
    (LinearEquiv.curry ℂ ℂ J I).symm.trans (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodComm I J))

def ratios (a : I → ℝ) (b : J → ℝ) (p : I × J) : ℂ := ↑((a p.1)⁻¹ * b p.2)

theorem readHom_action [DecidableEq I] [DecidableEq J] (B : Basis I ℂ V) (C : Basis J ℂ W)
    (g : V ≃ₗ[ℂ] V) (h : W ≃ₗ[ℂ] W) (sa : Spectrum c z t a)
    (hg : ∀ i, g (B i) = (a i : ℂ) • B i) (hh : ∀ j, h (C j) = (b j : ℂ) • C j)
    (X : V →ₗ[ℂ] W) :
    readHom B C (hom g h X) = ratios a b * readHom B C X := by
  funext p
  change LinearMap.toMatrix B C (hom g h X) p.2 p.1 =
    ratios a b p * LinearMap.toMatrix B C X p.2 p.1
  rw [hom,LinearMap.toMatrix_comp B C C,LinearMap.toMatrix_comp B B C,
    matrix_eq B g.symm (inverse_eq B g sa hg),matrix_eq C h hh,Matrix.diagonal_mul,
    Matrix.mul_diagonal,ratios,Complex.ofReal_mul]
  ring

def phaseValues (w : Coord l) (p : Fin l × Bool) : ℂ := Real.exp (pm (w p.1) p.2)

/-- The complexified symplectic frame is only required to give an ordinary
linear change of variables diagonalizing the action of the Cartan pair. -/
theorem symplectic_of_hom (B : Basis I ℂ V) (C : Basis J ℂ W)
    (g : V ≃ₗ[ℂ] V) (h : W ≃ₗ[ℂ] W) (sa : Spectrum c z t a)
    (hg : ∀ i, g (B i) = (a i : ℂ) • B i) (hh : ∀ j, h (C j) = (b j : ℂ) • C j)
    (P : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (Fin l × Bool → ℂ)) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ X, P (hom g h X) = phaseValues w * P X) :
    Nonempty (Symplectic (fun i ↦ (a i)⁻¹) b w) := by
  classical
  let F := (readHom B C).symm.trans P
  have he (x : I × J → ℂ) (p : Fin l × Bool) :
      F (ratios a b * x) p = phaseValues w p * F x p := by
    obtain ⟨X,rfl⟩ := (readHom B C).surjective x
    rw [← readHom_action B C g h sa hg hh]
    simp only [F,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,hp,Pi.mul_apply]
  obtain ⟨σ,hσ⟩ := match_diagonal _ _ _ he
  exact ⟨hw,σ,fun p ↦ Complex.ofReal_injective (hσ p)⟩

end BMSZ.Analysis.Weights
