import CombUnipotent.Analysis.IntegralFockOdd

/-! # Reversal of a noncompact path by a compact lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Filter Topology
variable [FiniteDimensional ℂ E] {D : Adapted C l}

namespace Line
variable (P : Line D)

/-- An inverse at the phase level and an actual compact conjugacy at the
group level. The latter excludes a scalar character on this subgroup. -/
structure Reflection (P : Line D) where
  law : ∀ t s, P.phase (t+s) = P.phase t * P.phase s
  reverse : ∀ t x, (P.phase t).val (C.L x) = C.L ((P.phase (-t)).val x)
  flip : Implementer l
  compact : flip.UnitaryFrame
  conjugate : ∀ t u, flip.op ((P.move t).op u) = (P.move (-t)).op (flip.op u)

variable {P} (R : Reflection P)

omit [FiniteDimensional ℂ E] in
include R in
theorem Reflection.odd (x : E) : P.Z (C.L x) = -C.L (P.Z x) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub,map_neg]
  have ha := (P.diff x (L.comp C.L)).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0:ℝ)).neg
    (by simp)
  have hb := P.diff (C.L x) L
  simp only [R.reverse] at hb
  simp only [Function.comp_def,Pi.neg_apply,LinearMap.comp_apply,neg_smul,one_smul] at ha
  exact sub_eq_zero.mpr (hb.unique ha)

omit [FiniteDimensional ℂ E] in
include R in
theorem Reflection.reverses (t : ℝ) (x : E) :
    (P.phase t).val (C.L ((P.phase t).val x)) = C.L x := by
  rw [R.reverse]
  change C.L ((P.phase (-t) * P.phase t).val x) = _
  rw [← R.law,neg_add_cancel,P.zero]
  rfl

omit [FiniteDimensional ℂ E] in
include R in
theorem Reflection.polar (t : ℝ) : Polar (turn l) (D.act (P.phase t)) := by
  refine ⟨turn_sq,turn_skew,D.symmetric _ (R.reverses t),D.reverse _ (R.reverses t),?_⟩
  intro x hx a h
  let s := t/2
  have he : P.phase t = P.phase s * P.phase s := by rw [← R.law,show s+s = t by unfold s; ring]
  have hn : D.act (P.phase s) x ≠ 0 := by
    intro h0
    have h1 := D.act_mul (P.phase s)⁻¹ (P.phase s) x
    rw [inv_mul_cancel,D.act_one,h0,map_zero] at h1
    exact hx h1
  have hp := real_inner_self_pos.mpr hn
  rw [← D.symmetric _ (R.reverses s),← D.act_mul,← he,h,real_inner_smul_left] at hp
  exact pos_of_mul_pos_left hp (real_inner_self_nonneg)

def scalar (P : Line D) (t : ℝ) : ℂ :=
  Heisenberg.pairing ((P.move t).op (Vacuum.vector l)) (Vacuum.vector l)

omit [FiniteDimensional ℂ E] in
include R in
theorem Reflection.real (t : ℝ) : (starRingEnd ℂ) (P.scalar t) = P.scalar t := by
  let v := Vacuum.vector l
  have e : (starRingEnd ℂ) (P.scalar t) = P.scalar (-t) := by
    rw [scalar,scalar,P.move_pair _ _ (-t),neg_neg,pairing_wave,pairing_wave,inner_conj_symm]
  obtain ⟨a,ha,hv⟩ := R.flip.vacuum R.compact
  have h : a * (starRingEnd ℂ) a = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ha,one_pow,Complex.ofReal_one]
  rw [e,scalar,scalar,← R.flip.iso ((P.move t).op _),R.conjugate,hv,map_smul]
  rw [pairing_wave,pairing_wave,map_smul,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc,mul_comm _ a,h,one_mul]

omit [FiniteDimensional ℂ E] in
theorem scalar_zero (P : Line D) : P.scalar 0 = 1 := by rw [scalar,P.one,Heisenberg.unit]

omit [FiniteDimensional ℂ E] in
theorem scalar_cont (P : Line D) : Continuous P.scalar := by
  change Continuous (fun t ↦ P.scalar t)
  simp only [scalar,pairing_wave]
  exact continuous_const.inner (wave_cont.comp (P.strong _))

omit [FiniteDimensional ℂ E] in
include R in
theorem Reflection.near : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (P.scalar t).re = ‖P.scalar t‖ := by
  have hc := (Complex.continuous_re.comp P.scalar_cont).continuousAt (x := 0)
  have hp : 0 < (P.scalar 0).re := by rw [P.scalar_zero,Complex.one_re]; exact one_pos
  filter_upwards [(hc.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with t ht
  exact (abs_of_pos ht).symm.trans (Complex.abs_re_eq_norm.mpr (Complex.conj_eq_iff_im.mp (R.real t)))

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
