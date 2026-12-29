import CombUnipotent.Analysis.NativeMass
import CombUnipotent.Analysis.NativeRadial
import CombUnipotent.Analysis.NativePositive

/-! # Spending a strict part of the exponent in Definition 6.5 -/

noncomputable section
namespace BMSZ.Analysis
open Real

theorem IsBounded.spend {n : ℕ} {c μ η : ℝ} {Ξ F : Coord n → ℝ}
    (hf : IsBounded c μ Ξ F) (hp : ∀ t, 0 < Ξ t) (hc : 0 < c) (h : η < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, F t ≤ C * (exp (-(c/2) * η * mass t) * Ξ t) := by
  obtain ⟨A,k,hA,hf⟩ := hf
  let d := c / 2 * (μ - η)
  have hd : 0 < d := mul_pos (by positivity) (sub_pos.mpr h)
  let m := 2*k
  let C := (m.factorial : ℝ) / d^m * exp d
  have hC : 0 < C := by unfold C; positivity
  have hb (t : Coord n) : invariantPoly k t ≤ C * exp (d * mass t) := by
    have ht := mass_nonneg t
    apply (invariantPoly_le k t).trans
    have ha := pow_div_factorial_le_exp _ (show 0 ≤ d * (1 + mass t) by positivity) m
    rw [mul_pow, mul_add, mul_one, exp_add] at ha
    apply (mul_le_mul_iff_right₀ (pow_pos hd m)).mp
    exact ((div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp ha).trans_eq (by
      unfold C
      field_simp)
  have hψ : 0 < psiConst n c μ := exp_pos _
  refine ⟨A * C * psiConst n c μ, by positivity, fun t ↦ (hf t).trans ?_⟩
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hb t) hA.le)
    (psi_comparison hc.le μ t).1 (rpow_pos_of_pos (psi_pos _ _) _).le
    (by positivity)) (hp t).le).trans_eq
  have he : exp (-(c/2)*η*mass t) = exp (d * mass t) * exp (-(c/2)*μ*mass t) := by
    rw [← exp_add]
    unfold d
    congr 1
    ring
  rw [he]
  ring

namespace SectionTen.InductionStep.ClassicalGroup
open QuotientDual

variable (A : ClassicalGroup)

def decay (η : ℝ) (g : A.G) :=
  exp (-(A.sig.kind.mult / 2) * η * mass (A.native.coord g))

theorem decay_pos (η : ℝ) (g : A.G) : 0 < A.decay η g := exp_pos _

theorem decay_cont (η : ℝ) : Continuous (A.decay η) := by
  have := A.continuous
  unfold decay mass
  fun_prop

theorem decay_compact (η : ℝ) (k l : A.native.K) (g : A.G) :
    A.decay η (k * g * l) = A.decay η g := by
  rw [decay, A.native.compact_coord, decay]

def damped (η : ℝ) (g : A.G) := A.decay η g * A.native.spherical g

theorem damped_cont (η : ℝ) : Continuous (A.damped η) :=
  (A.decay_cont η).mul A.native.formula.cont

theorem damped_pos (η : ℝ) (g : A.G) : 0 < A.damped η g :=
  mul_pos (A.decay_pos η g) (A.native.formula.pos g)

theorem damped_compact (η : ℝ) (k l : A.native.K) (g : A.G) :
    A.damped η (k * g * l) = A.damped η g := by
  unfold damped
  rw [A.decay_compact, ← A.native.identify, A.native.compact_coord, A.native.identify]

theorem spend {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {ρ : A.G →* (E →L[ℂ] E)}
    {J : Pairing E V} {μ η : ℝ}
    (h : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile ρ J)
    (he : η < μ) :
    ∃ (C : ℝ) (p : Seminorm ℂ E) (q : Seminorm ℂ V), 0 < C ∧ Continuous p ∧ Continuous q ∧
      ∀ g x v, ‖J (ρ g x) v‖ ≤ C * p x * q v * A.damped η g := by
  obtain ⟨U,p,q,_,hU,hp,hq,hb⟩ := h.control A.native.hc.pos
  obtain ⟨C,hC,hc⟩ := hU.spend A.native.hc.pos (Positive.Data.mult_pos _) he
  refine ⟨C,p,q,hC,hp,hq, fun g x v ↦ (hb g x v).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (hc (A.native.coord g))
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))).trans_eq
  rw [A.native.identify, damped, decay]
  ring

end SectionTen.InductionStep.ClassicalGroup
end BMSZ.Analysis
