import CombUnipotent.Analysis.NativeMatchingPositive
import CombUnipotent.Analysis.NativeDiagonal

/-! # A pure tensor bound in the topology of the original source -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory
open scoped NNReal

namespace Positive.Matching

variable {E V T R : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup R] [Module ℂ R] [TopologicalSpace R]

def PureMajorant (J : Pairing E V) (F : Form E)
    (a : T →L⋆[ℂ] R) (D : Pairing (CompletedTensor E T) (CompletedTensor V R)) : Prop :=
  ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ T), Continuous p ∧ Continuous q ∧
    ∀ (x : domain F J) (y : T),
      (D (pureTensor (first F J x) y) (pureTensor (second F J x) (a y))).re ≤
        (p (first F J x) * q y)^2

variable {G : Type} [Group G] [MeasurableSpace G] {dg : Measure G}
  [IsTopologicalAddGroup E] {π : G →* (E →L[ℂ] E)} {J : Pairing E V} {F : Form E}
  {P : Seminorm ℂ (CompletedTensor E T)} {Q : Seminorm ℂ (CompletedTensor V R)} {c : ℝ}
  {M : G → Pairing T R} {Z : G → ℝ} {a : T →L⋆[ℂ] R}

theorem pure_majorant (I : MatrixIntegral dg (Symplectic.coefficients π J) M P Q c)
    (h : DiagonalBound dg Z π J F) {q : Seminorm ℂ T} (hq : Continuous q)
    (hb : ∀ g y, ‖M g y (a y)‖ ≤ (q y)^2 * Z g) :
    PureMajorant J F a I.form := by
  obtain ⟨C,p,hC,hp,h⟩ := h
  let d : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩
  refine ⟨d • p, q, continuous_const.mul hp, hq, fun x y ↦ ?_⟩
  obtain ⟨hi,he⟩ := h (first F J x) (second F J x) (represents F J x)
  rw [I.formula]
  apply (Complex.re_le_norm _).trans
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (I.integrable _ _ _ _).norm (hi.const_mul ((q y)^2)) ?_).trans
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg (q y))).trans_eq
    change _ = (Real.sqrt C * p (first F J x) * q y)^2
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, mul_comm]
  intro g
  change ‖J (π g (first F J x)) (second F J x) * M g y (a y)‖ ≤
    (q y)^2 * (Z g * ‖F (first F J x) (π g (first F J x))‖)
  rw [norm_mul, represents, ← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)

end Positive.Matching

namespace SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Heisenberg TensorIdentification RootDensity

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

include P in
theorem rate_at_source (g : A.G) : jointRate S A (1,g) = A.decay S.sig.dim g := by
  simp [jointRate, S.native.origin, joint, mixed, mass,
    decay, P.dual, Kind.dual_mult, Kind.alpha, neg_mul]

theorem oscillator_diagonal :
    ∃ q : Seminorm ℂ (Model P.dim), Continuous q ∧
      ∀ g y, ‖P.ω.coeff (1,g) y (conjugation y)‖ ≤ (q y)^2 * A.decay S.sig.dim g := by
  obtain ⟨p,r,hp,hr,h,_⟩ := P.lemma_6_8
  let s := r.comp (conjugation (l := P.dim)).toLinearMap
  refine ⟨p+s,hp.add (hr.comp conjugation.continuous), fun g y ↦ ?_⟩
  apply (h (1,g) y (conjugation y)).trans
  rw [P.rate_at_source, add_apply, sq]
  apply mul_le_mul_of_nonneg_right _ (A.decay_pos _ _).le
  exact mul_le_mul (le_add_of_nonneg_right (apply_nonneg s y))
    (le_add_of_nonneg_left (apply_nonneg p y)) (apply_nonneg s y)
    (add_nonneg (apply_nonneg p y) (apply_nonneg s y))

end SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
end BMSZ.Analysis
