import CombUnipotent.Theory.GoodIntegralOscillatorPositive
import CombUnipotent.Theory.SiegelVacuumEndpoint

/-! # Haar positivity on the exceptional vacuum line in Lemma 7.9(d) -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
open RootDensity ActualMargins
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult

namespace Average

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type}
  (Z : F.Residue I) (hs : Setup s xs q) (i : Cases s xs) (hc : s = .Cstar) (j : I)

theorem line {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {C : Positive.Form X} (e : X ≃L[ℂ] ℂ) {u : X} (hu : u ≠ 0) {a : ℝ}
    (h : C u u = (a : ℂ)) (x : X) : C x x = ((‖e x / e u‖ ^ 2 * a : ℝ) : ℂ) := by
  have hv : e u ≠ 0 := (map_ne_zero_iff e e.injective).mpr hu
  let z := e x / e u
  have hz : z • u = x := by
    apply e.injective
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  change _ = ((‖z‖ ^ 2 * a : ℝ) : ℂ)
  rw [← hz,map_smulₛₗ C,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,Complex.conj_mul',h,Complex.ofReal_mul,Complex.ofReal_pow]

theorem endpoint (hk : xs.sum = 2) :
    UnitaryForm (fun g ↦ residual (Z.d j).ambient g)
      (haar (Z.d j) (SiegelVacuum.lower Z hs i hc j)) := by
  have ht := hermitian (Z.d j) (SiegelVacuum.lower Z hs i hc j)
  refine ⟨ht.cont,ht.symm,?_,ht.invariant⟩
  obtain ⟨e⟩ := SiegelCharacter.lower_line Z hk j
  have hv := vacuum (Z.d j) (SiegelVacuum.lower Z hs i hc j) (Z.phase j)
  obtain ⟨a,ha,he⟩ :=
    ground_positive (Z.d j) (SiegelVacuum.lower Z hs i hc j) (Z.phase j)
  intro x hx
  have hm := (map_ne_zero_iff e e.injective).mpr hx
  have hn := (map_ne_zero_iff e e.injective).mpr hv
  rw [line e hv he,Complex.ofReal_re]
  exact mul_pos (pow_pos (norm_pos_iff.mpr (div_ne_zero hm hn)) _) ha

theorem lower (h : ClassicalInput) :
    UnitaryForm (fun g ↦ residual (Z.d j).ambient g)
      (haar (Z.d j) (SiegelVacuum.lower Z hs i hc j)) := by
  by_cases hk : xs.sum = 2
  · exact endpoint Z hs i hc j hk
  have hn := Z.size j
  have he := hs.star_even (by rw [hc]; rfl)
  exact unitary _ _ (Z.phase j) h (by omega)

include hc hs i in
theorem lower_result (h : ClassicalInput) : Conclusion (Z.d j).ambient := by
  by_cases hk : xs.sum = 2
  · exact ⟨⟨_,_,vacuum (Z.d j) (SiegelVacuum.lower Z hs i hc j) (Z.phase j)⟩,
      ⟨_,endpoint Z hs i hc j hk⟩,SiegelCharacter.lower_irr Z hk j⟩
  have hn := Z.size j
  have he := hs.star_even (by rw [hc]; rfl)
  exact actual _ (SiegelVacuum.lower Z hs i hc j) (Z.phase j) h (by omega)

end Average
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
