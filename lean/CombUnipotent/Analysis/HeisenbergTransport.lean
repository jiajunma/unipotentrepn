import CombUnipotent.Analysis.HeisenbergComposition
import CombUnipotent.Analysis.HeisenbergChart

/-! # Changing polarization and removing the projective ambiguity -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Implementer

variable (T S : Implementer l)

def transport : Implementer l := (T.trans S).trans T.undo

theorem transport_sym (a : Point l) :
    (T.transport S).sym a = T.sym.symm (S.sym (T.sym a)) := rfl

theorem transport_op (u : Model l) :
    (T.transport S).op u = T.op.symm (S.op (T.op u)) := rfl

theorem transport_fixed (h : T.UnitaryFrame) (hS : S.op (Vacuum.vector l) = Vacuum.vector l) :
    (T.transport S).op (Vacuum.vector l) = Vacuum.vector l := by
  obtain ⟨ζ,_,he⟩ := T.vacuum h
  rw [transport_op,ContinuousLinearEquiv.symm_apply_eq,he,map_smul,hS]

theorem transport_vacuum (h : T.UnitaryFrame) :
    pairing ((T.transport S).op (Vacuum.vector l)) (Vacuum.vector l) =
      pairing (S.op (Vacuum.vector l)) (Vacuum.vector l) := by
  obtain ⟨ζ,hζ,he⟩ := T.vacuum h
  rw [transport_op,← T.iso,ContinuousLinearEquiv.apply_symm_apply,he,map_smul]
  simp only [pairing_wave,map_smul,inner_smul_left,inner_smul_right,← mul_assoc]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hζ]
  simp

theorem commute_of_fixed (h : S.op (Vacuum.vector l) = Vacuum.vector l)
    (hn : pairing (T.op (Vacuum.vector l)) (Vacuum.vector l) ≠ 0)
    (he : ∀ a, T.sym (S.sym a) = S.sym (T.sym a)) (u : Model l) :
    T.op (S.op u) = S.op (T.op u) := by
  obtain ⟨ζ,_,hz⟩ := (S.trans T).projective (T.trans S) he
  change ∀ v, T.op (S.op v) = ζ • S.op (T.op v) at hz
  have h0 := congrArg (fun v ↦ pairing v (Vacuum.vector l)) (hz (Vacuum.vector l))
  rw [h] at h0
  have hpair (v w : Model l) : pairing (ζ • v) w = ζ * pairing v w := by
    simp only [pairing_wave,map_smul,inner_smul_right]
  rw [hpair] at h0
  have hf (v : Model l) : pairing (S.op v) (Vacuum.vector l) =
      pairing v (Vacuum.vector l) := by simpa only [h] using S.iso v (Vacuum.vector l)
  rw [hf] at h0
  have hζ : ζ = 1 := mul_right_cancel₀ hn (h0.symm.trans (one_mul _).symm)
  rw [hz,hζ,one_smul]

theorem positive_diagonal (w : Coord l) (h : ∀ a, T.sym a = diagonal w a)
    (hpos : ∃ b : ℝ, 0 < b ∧ pairing (T.op (Vacuum.vector l)) (Vacuum.vector l) = b)
    (u : Model l) : T.op u = scale w u := by
  obtain ⟨ζ,hζ,hz⟩ := diagonal_unique w T.op.toContinuousLinearMap T.iso
    (by intro a v; change T.op _ = _; rw [T.cov,h]; rfl)
  change ∀ v, T.op v = ζ • scale w v at hz
  obtain ⟨b,hb,he⟩ := hpos
  have hp : 0 < ∏ i, RankOne.overlap (w i) :=
    Finset.prod_pos fun i _ ↦ by rw [RankOne.overlap_eq]; exact exp_pos _
  rw [hz,vacuum_coefficient] at he
  have hf := congrArg norm he
  rw [norm_mul,hζ,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hb.le,
    Real.norm_of_nonneg hp.le] at hf
  rw [hf] at he
  have hc : ζ = 1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne')
    (he.trans (one_mul _).symm)
  rw [hz,hc,one_smul]

end Implementer

end BMSZ.Analysis.Heisenberg
