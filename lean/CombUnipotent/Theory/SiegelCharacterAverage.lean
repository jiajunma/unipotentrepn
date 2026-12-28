import CombUnipotent.Theory.SiegelCharacterPairing

/-! # The boundary quotient as an actual compact integral -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L) (B' : ScalarSection u (reciprocal ψ) L')

def average : L.X →L[ℂ] ℂ :=
  let M : C(R.native.K,ℂ) →L[ℂ] ℂ :=
    ((Cutoff.form R.dk).flip (ContinuousMap.const _ 1)).mkContinuous (R.dk.real Set.univ)
      (fun f ↦ by
        change ‖∫ a, f a * (1 : ℂ) ∂R.dk‖ ≤ _
        have he : ‖∫ a, f a * (1 : ℂ) ∂R.dk‖ ≤ ∫ _ : R.native.K, ‖f‖ ∂R.dk := by
          apply norm_integral_le_of_norm_le (integrable_const _)
          exact Filter.Eventually.of_forall fun a ↦ by rw [mul_one]; exact f.norm_coe_le_norm a
        simpa only [integral_const,smul_eq_mul] using he)
  M.comp B.compact

theorem average_apply (x : L.X) : average B x = ∫ a, B.compact x a ∂R.dk := by
  change (∫ a, B.compact x a * (1 : ℂ) ∂R.dk) = _
  simp

theorem average_invariant (hψ : Continuous ψ) (ht : u.frame.native.char (reciprocal ψ) = 1)
    (g : R.G) (x : L.X) : average B (L.τ g x) = average B x := by
  obtain ⟨b,t,hb⟩ := jacobian u.frame.native hψ g
  have hj (a) : u.frame.native.char ψ (t a) * 1 = (b.jac a : ℂ) := by
    simpa only [ht,MonoidHom.one_apply] using (hb a).2
  have h := Cutoff.pairing_invariant b _ (fun _ ↦ 1) hj (B.compact x).continuous.measurable
    (measurable_const (a := (1 : ℂ)))
  rw [average_apply,average_apply]
  simp only [Cutoff.pairing,Cutoff.translate,mul_one] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a ↦ compact_translate B (hb a).1 x

theorem average_onto (hψ : Continuous ψ)
    (hr : ∀ t, u.frame.native.char ψ t = (‖u.frame.native.char ψ t‖ : ℂ)) :
    Function.Surjective (average B) := by
  intro z
  have hn : 0 < R.dk.real Set.univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos R.dk Set.univ_nonempty).ne' (measure_ne_top _ _)
  obtain ⟨x,hx⟩ := compact_constant B hψ hr (z / R.dk.real Set.univ)
  refine ⟨x,?_⟩
  simp_rw [average_apply,hx,integral_const,Complex.real_smul]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hn.ne')


/-- The normalized dual admits an invariant constant section and the
direct representation has the compact average as a trivial quotient. -/
theorem quotient (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
    (hψ : u.frame.native.Natural ψ) :
    Function.Surjective (average B) ∧ (∀ g x, average B (L.τ g x) = average B x) ∧
    ∃ y : L'.X, (∀ a, B'.compact y a = 1) ∧ ∀ g, L'.τ g y = y := by
  have ht := (boundary u.frame.native hs (Submodule.zero_mem _) hψ hc hk).2
  have h := average_onto B hψ.continuous
    (fun t ↦ scalar_is_real _ (quaternion_real _ (.inl hc) hψ t))
  obtain ⟨y,hy⟩ := compact_constant B' (hψ.continuous.comp continuous_inv)
    (fun t ↦ scalar_inverse_is_real _ (quaternion_real _ (.inl hc) hψ t)) 1
  exact ⟨h,average_invariant B hψ.continuous ht,y,hy,fixed_constant B' ht y 1 hy⟩

end BMSZ.Theory.SiegelCharacter
