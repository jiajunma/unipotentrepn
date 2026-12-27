import CombUnipotent.Analysis.SharpPowerPair

/-! # A common seminorm estimate on the principal series and on its restrictions -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.ClassicalRoots
open SectionTen.InductionStep Principal.Model
variable (A : ClassicalGroup) {s : ℝ}

open QuotientDual Symplectic

theorem principal_majorant (hs : s ≤ 1) (x : A.G) (f h : Sections A) :
    ‖dualPairing A (principal A s x f) h‖ ≤ ‖f‖ * ‖h‖ * majorant A s (A.native.coord x) := by
  rw [dualPairing,Frame.pair_apply,majorant,← xi_native,Iwasawa.xi,← integral_const_mul,
    ← integral_const_mul]
  have hc : Continuous fun k : compactPart A ↦ ‖f‖ * ‖h‖ * (cost A s (A.native.coord x) *
      (nativePicture A).j (k*A.native.cover.proj x)) :=
    continuous_const.mul (continuous_const.mul ((nativePicture A).cont_j.comp
      (continuous_subtypeVal.mul continuous_const)))
  apply norm_integral_le_of_norm_le
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  filter_upwards with k
  have h₀ : 0 ≤ multiplierAt A s x k := (exp_pos _).le
  rw [principal_apply,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀,
    mul_assoc,mul_comm (multiplierAt _ _ _ _)]
  exact mul_le_mul (mul_le_mul (f.norm_coe_le_norm _) (h.norm_coe_le_norm _)
    (norm_nonneg _) (norm_nonneg _)) (multiplier_upper A hs x k) h₀
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem principal_bounded (hs : s ≤ 1) :
    Bounded A.native.geometry A.sig.kind.mult (order A s) A.native.profile
      (principal A s) (dualPairing A) :=
  ⟨majorant A s ∘ A.native.coord,normSeminorm ℂ _,normSeminorm ℂ _,
    fun _ ↦ mul_pos (exp_pos _) (A.native.hc.pos _),
    (RadialPolynomial.definition_6_5 _ (fun t ↦ (A.native.hc.pos t).le) _).mpr
      ⟨_,majorant_bounded A s,fun _ ↦ le_rfl⟩,
    continuous_norm,continuous_norm,principal_majorant A hs⟩

end BMSZ.Analysis.Sharp
