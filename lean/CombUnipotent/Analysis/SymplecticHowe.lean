import CombUnipotent.Analysis.SymplecticAction
import CombUnipotent.Classical.Equivariance

/-! # Real symplectic diagonalization of the classical pair -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  [FiniteDimensional ℂ V] {hd : C.IsHoweDual D}
  {I I' : Type*} [Fintype I] [Fintype I']
  {n m c z z' : ℕ} {t : Coord n} {r : Coord m}
  {a : I → ℝ} {b : I' → ℝ}

def pair (hd : C.IsHoweDual D) (g : C.realGroup) (h : D.realGroup) :
    (C.howeSpace D hd).realGroup :=
  ⟨ClassicalSpace.howeAction (g.val,h.val), C.howeAction_mem_realGroup D hd g.property h.property⟩

theorem pair_apply (g : C.realGroup) (h : D.realGroup) (X : V →ₗ[ℂ] W) :
    (pair hd g h).val X = hom g.val h.val X := rfl

theorem pair_mul (g g' : C.realGroup) (h h' : D.realGroup) :
    pair hd (g*g') (h*h') = pair hd g h * pair hd g' h' := rfl

theorem pair_reverse (g : C.realGroup) (h : D.realGroup)
    (hg : ∀ x, g.val (C.L (g.val x)) = C.L x)
    (hh : ∀ y, h.val (D.L (h.val y)) = D.L y) (X : V →ₗ[ℂ] W) :
    (pair hd g h).val (C.homL D ((pair hd g h).val X)) = C.homL D X := by
  have he (x : V) : g.val.symm (C.L (g.val.symm x)) = C.L x := by
    obtain ⟨y,rfl⟩ := g.val.surjective x
    rw [g.val.symm_apply_apply]
    apply g.val.injective
    rw [g.val.apply_symm_apply,hg]
  ext x
  change h.val (D.L (h.val (X (g.val.symm (C.L (g.val.symm x)))))) = D.L (X (C.L x))
  rw [he,hh]

theorem pair_positive (g : C.realGroup) (h : D.realGroup)
    (B : Basis I ℂ V) (B' : Basis I' ℂ W) (sa : Spectrum c z t a) (sb : Spectrum c z' r b)
    (hg : ∀ i, g.val (B i) = (a i : ℂ) • B i) (hh : ∀ i, h.val (B' i) = (b i : ℂ) • B' i)
    (X : V →ₗ[ℂ] W) (hX : X ≠ 0) (d : ℝ) (he : (pair hd g h).val X = (d : ℂ) • X) :
    0 < d := by
  classical
  have hm : readHom B B' X ≠ 0 := (map_ne_zero_iff _ (readHom B B').injective).mpr hX
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hm
  have hr := congrArg (readHom B B') he
  rw [pair_apply,readHom_action B B' g.val h.val sa hg hh,map_smul] at hr
  have h₀ : (a p.1)⁻¹ * b p.2 = d :=
    Complex.ofReal_injective (mul_right_cancel₀ hp (congrFun hr p))
  rw [← h₀]
  exact mul_pos (inv_pos.mpr (sa.positive _)) (sb.positive _)

theorem pair_polar (F : Adapted (C.howeSpace D hd) l) (g : C.realGroup) (h : D.realGroup)
    (B : Basis I ℂ V) (B' : Basis I' ℂ W) (sa : Spectrum c z t a) (sb : Spectrum c z' r b)
    (hg : ∀ i, g.val (B i) = (a i : ℂ) • B i) (hh : ∀ i, h.val (B' i) = (b i : ℂ) • B' i)
    (hL : ∀ x, g.val (C.L (g.val x)) = C.L x)
    (hL' : ∀ y, h.val (D.L (h.val y)) = D.L y) :
    Polar (turn l) (F.act (pair hd g h)) :=
  F.polar _ (pair_reverse (hd := hd) g h hL hL') (pair_positive g h B B' sa sb hg hh)

end BMSZ.Analysis.Symplectic
