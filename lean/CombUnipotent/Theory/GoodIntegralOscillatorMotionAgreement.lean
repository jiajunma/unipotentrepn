import CombUnipotent.Theory.GoodIntegralOscillatorMotionUnitary

/-! # Differentiating a comparison of two compact polynomial evaluations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]
open Skew
open Complex (I)
variable {Z W : ι × ι → ℂ} {q t p : Entries ι}

def test (Z : ι × ι → ℂ) : Entries ι →ₗ[ℂ] ℂ where
  toFun := eval Z
  map_add' := map_add _
  map_smul' := by
    intro c p
    rw [smul_eq_C_mul,map_mul,eval_C,RingHom.id_apply,smul_eq_mul]

variable [DecidableEq ι]

def Agreement (Z W : ι × ι → ℂ) (q t p : Entries ι) : Prop :=
  ∀ M ∈ Matrix.unitaryGroup ι ℂ,
    eval Z (apply (tensor M) q) =
      eval Z (apply (tensor M) t) * eval W (apply (tensor (bar M)) p)

theorem Agreement.skewHermitian (h : Agreement Z W q t p)
    {H : ι → ι → ℂ} (hu : opposite H = -H) :
    eval Z (field (delta H) q) =
      eval Z (field (delta H) t) * eval W p +
      eval Z t * eval W (field (delta (bar H)) p) := by
  obtain ⟨A,h₀,hd,hk⟩ := exponential hu
  have hb : start (bar ∘ A) := by
    intro i j
    change conj (A 0 i j) = _
    rw [h₀]
    split <;> simp
  have hd' : tangent (bar ∘ A) (bar H) := by
    intro i j
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hd i j)
  have dr := (derivative (begin_tensor h₀) (tangent_tensor h₀ hd) t (test Z)).fun_mul
    (derivative (begin_tensor hb) (tangent_tensor hb hd') p (test W))
  rw [identity (begin_tensor h₀),identity (begin_tensor hb)] at dr
  have hl := derivative (begin_tensor h₀) (tangent_tensor h₀ hd) q (test Z)
  have he (s : ℝ) : test Z (apply ((tensor ∘ A) s) q) =
      test Z (apply ((tensor ∘ A) s) t) * test W (apply ((tensor ∘ bar ∘ A) s) p) :=
    h _ (hk s)
  simp_rw [he] at hl
  exact hl.unique dr

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
