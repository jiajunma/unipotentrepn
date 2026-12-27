import CombUnipotent.Analysis.HeisenbergExistence

/-! # The unique lift with positive vacuum coefficient -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Implementer

variable (T S : Implementer l)

def value : ℂ := pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)

def Positive : Prop := ∃ b : ℝ, 0 < b ∧ T.value = b

theorem value_nonzero (h : T.Positive) : T.value ≠ 0 := by
  obtain ⟨b,hb,e⟩ := h
  exact e.trans_ne (Complex.ofReal_ne_zero.mpr hb.ne')

theorem val_norm (h : T.Positive) : T.value = (↑‖T.value‖ : ℂ) := by
  obtain ⟨b,hb,e⟩ := h
  rw [e,Complex.norm_real,Real.norm_of_nonneg hb.le]

theorem positive_of_fixed (h : T.op (Vacuum.vector l) = Vacuum.vector l) : T.Positive :=
  ⟨1,one_pos,by rw [value,h,unit,Complex.ofReal_one]⟩

theorem value_smul {ζ : ℂ} (h : ∀ u, T.op u = ζ • S.op u) :
    T.value = ζ * S.value := by
  rw [value,value,h]
  simp only [pairing_wave,map_smul,inner_smul_right]

theorem normalize_eq (h : ∀ a, T.sym a = S.sym a) (hs : S.Positive) :
    T.value ≠ 0 ∧ ∀ u, S.op u = ((↑‖T.value‖ : ℂ) / T.value) • T.op u := by
  obtain ⟨ζ,hζ,he⟩ := T.projective S h
  have hv := S.value_nonzero hs
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ.trans_ne one_ne_zero)
  have hn : (↑‖T.value‖ : ℂ) = S.value := by
    rw [T.value_smul S he,norm_mul,hζ,one_mul,← S.val_norm hs]
  rw [hn,T.value_smul S he]
  refine ⟨mul_ne_zero hz hv,fun u ↦ ?_⟩
  rw [he,smul_smul,show S.value / (ζ * S.value) * ζ = 1 by field_simp,one_smul]

theorem unique_pos (h : ∀ a, T.sym a = S.sym a) (ht : T.Positive) (hs : S.Positive)
    (u : Model l) : T.op u = S.op u := by
  have he := (T.normalize_eq S h hs).2 u
  rw [← T.val_norm ht,div_self (T.value_nonzero ht),one_smul] at he
  exact he.symm

def rotate (ζ : ℂ) (hz : ‖ζ‖ = 1) : Implementer l where
  op := ContinuousLinearEquiv.ofContinuousLinearMap
    (ζ • T.op.toContinuousLinearMap) (ζ⁻¹ • T.op.symm.toContinuousLinearMap)
    (by
      ext1 u
      have h : ζ ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
      simp [smul_smul,h])
    (by
      ext1 u
      have h : ζ ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
      simp [smul_smul,h])
  sym := T.sym
  iso u v := by
    change pairing (ζ • T.op u) (ζ • T.op v) = _
    rw [← T.iso u v]
    simp only [pairing_wave,map_smul,inner_smul_left,inner_smul_right,← mul_assoc]
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  cov a u := by
    change ζ • T.op (rho a u) = rho (T.sym a) (ζ • T.op u)
    rw [T.cov,map_smul]

theorem fixed_of_unitary (h : T.UnitaryFrame) :
    ∃ S : Implementer l, S.sym = T.sym ∧ S.op (Vacuum.vector l) = Vacuum.vector l := by
  obtain ⟨ζ,hζ,he⟩ := T.vacuum h
  have hn := norm_ne_zero_iff.mp (hζ.trans_ne one_ne_zero)
  refine ⟨T.rotate ζ⁻¹ (by simp [hζ]),rfl,?_⟩
  change ζ⁻¹ • T.op _ = _
  rw [he,inv_smul_smul₀ hn]

theorem pos_left (ht : T.Positive) (h : S.op (Vacuum.vector l) = Vacuum.vector l) :
    (S.trans T).Positive := by
  have h' : (S.trans T).value = T.value := by
    change pairing (T.op (S.op _)) _ = _
    rw [h]; rfl
  unfold Positive
  rwa [h']

theorem pos_right (ht : T.Positive) (h : S.op (Vacuum.vector l) = Vacuum.vector l) :
    (T.trans S).Positive := by
  have h' : (T.trans S).value = T.value := by
    change pairing (S.op (T.op _)) _ = _
    simpa only [h,value] using S.iso (T.op (Vacuum.vector l)) (Vacuum.vector l)
  unfold Positive
  rwa [h']

end Implementer

end BMSZ.Analysis.Heisenberg
