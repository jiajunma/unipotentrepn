import CombUnipotent.Theory.JAMSOrdinaryPeriods
import CombUnipotent.Theory.JAMSOrdinaryPeriodsProofs
import CombUnipotent.Theory.JAMSOrdinaryPeriodsIdentities
import CombUnipotent.Theory.JAMSScalarPaths
import CombUnipotent.Theory.JAMSWeakFlow

/-! # A coordinate circle with ordinary return and the shifted root product -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open RankTwo Minimal Real

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [SeparatingDual ℂ V]

/-- A full return with the opposite scalar on a proposed eigenvector
excludes that eigenvalue without any spectral decomposition. -/
theorem ordinary_shift {A : Module.End ℂ V} {u : ℝ → V →L[ℂ] V}
    (h : WeakFlow u (Complex.I • A)) (hp : ∀ v, u (2 * π) v = v)
    (a : ℂ) (ha : Complex.exp (((2 * π : ℝ) : ℂ) * -(Complex.I * a)) = -1) :
    Function.Injective (A - a • (1 : Module.End ℂ V)) := by
  apply shifted_factor_injective
  intro v hv
  by_contra hn
  obtain ⟨L, hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  let f : ℝ → ℂ := fun t ↦ L (u t v)
  have hf (t : ℝ) : HasDerivAt f (Complex.I * a * f t) t := by
    have hd := weak_right h v L t
    simpa only [f, LinearMap.smul_apply, hv, map_smul, smul_eq_mul, mul_assoc] using hd
  have hper : f (2 * π) = f 0 := by simp only [f, hp, h.1]
  have hz := return_zero f _ _ ha hper (SplitCenter.constant_coefficient _
    (fun t ↦ half_integrating_factor f _ t (hf t)) _)
  apply hL
  simpa only [f, h.1] using hz

/-- Two distinct ordinary coordinate circles and a compact root cannot
satisfy these relations on a common nonzero finite piece. -/
theorem ordinary_pair_obstruction {A B E F : Module.End ℂ V}
    {u w : ℝ → V →L[ℂ] V}
    (hu : WeakFlow u (Complex.I • A)) (hup : ∀ v, u (2 * π) v = v)
    (hw : WeakFlow w (Complex.I • B)) (hwp : ∀ v, w (2 * π) v = v)
    (hcomm : ∀ v, A (E v) - E (A v) = E v)
    (hm : E * F = (A - (1 / 2 : ℂ) • 1) * (B + (1 / 2 : ℂ) • 1))
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] [Nontrivial S]
    (hA : ∀ v ∈ S, A v ∈ S)
    (hE : ∀ v ∈ S, E v ∈ S) (hF : ∀ v ∈ S, F v ∈ S) : False := by
  have hi := ordinary_shift hu hup (1 / 2) positive_half_return
  have hj := ordinary_shift hw hwp (-(1 / 2)) negative_half_return
  rw [neg_smul, sub_neg_eq_add] at hj
  have he := injective_product E F _ _ hm hi hj
  let a : Module.End ℂ S := A.restrict hA
  let e : Module.End ℂ S := E.restrict hE
  let f : Module.End ℂ S := F.restrict hF
  have hi' : Function.Injective (e * f) := by
    intro x y h
    exact Subtype.ext (he (congrArg (fun z : S ↦ (z : V)) h))
  let g : S ≃ₗ[ℂ] S := LinearEquiv.ofBijective e (left_factor_bijective e f hi')
  have h' : ∀ v, a (g v) - g (a v) = g v := fun v ↦ Subtype.ext (hcomm v)
  exact trace_translation_absurd a g (conjugate_translation a g h')

end BMSZ.Theory.Paper.JAMS
