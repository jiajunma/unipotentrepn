import CombUnipotent.Howe.ScalarEvenRule
import CombUnipotent.Howe.ScalarEvenFibre
import CombUnipotent.Analysis.StarGenerationDual

/-! # Simplicity from the unit section and the compact pairing -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Matrix ComplexConjugate
open SiegelLength MeasureTheory
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}
variable (E : SiegelWitt.Basis u (form m))
variable (S : ScalarSection u 1 L) {r : ℝ}
  (hn : ∀ p, u.frame.native.char 1 p = ((‖(plane u.frame.native).det p‖ ^ r : ℝ) : ℂ))

variable {d : ℕ} (hr : 2*(r:ℂ) = 2*(d:ℂ)-1)

include E hn hr

/-- The annihilator of a closed invariant subspace containing the unit section
vanishes. All translated polynomial moments are tested on the same plane. -/
theorem ann_zero (N : Invariant L.τ) {v : L.X} (hv : v ∈ N.val)
    (he : ∀ a, S.compact v a = 1) {y : L.X} (hy : y ∈ ((self_source S).ann N).val) :
    y = 0 := by
  have h := polynomial_values E S hn hr N.prop hv he
  apply S.inj
  ext1 a
  rw [map_zero]
  change S.compact y a = 0
  rw [← S.translate]
  apply moments E S hn
  intro p hp
  obtain ⟨x,hx,hp'⟩ := h hp
  have ha := ((self_source S).ann N).prop.2 a.val y hy
  have ht := (self_source S).mem_ann.mp ha x hx
  change (∫ b, S.compact x b * S.compact (L.τ a.val y) b ∂R.dk) = 0 at ht
  have eq (b : R.native.K) : p b = S.compact x b := (congrFun hp' b).symm
  simp_rw [eq]
  exact ht

/-- Separation in the actual smooth topology gives cyclicity of the constant. -/
theorem cyclic {M : Submodule ℂ L.X} (hM : SiegelResidual.Subrepresentation L.τ M)
    {v : L.X} (hv : v ∈ M) (he : ∀ a, S.compact v a = 1) : M = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  let N : Invariant L.τ := ⟨M,hM⟩
  obtain ⟨y,hy,hxy⟩ := (self_source S).separates N hx
  exact hxy (by rw [ann_zero E S hn hr N hv he hy,map_zero])

/-- In a proper subspace the mean of every compact picture is zero. -/
theorem average_zero {M : Submodule ℂ L.X} (hM : SiegelResidual.Subrepresentation L.τ M)
    (hm : M ≠ ⊤) {x : L.X} (hx : x ∈ M) : SiegelCharacter.average S x = 0 := by
  obtain ⟨y,hy,h⟩ := mean_section S hM hx
  by_contra hd
  apply hm
  apply cyclic E S hn hr hM (M.smul_mem (SiegelCharacter.average S x)⁻¹ hy)
  intro a
  rw [map_smul,smul_apply,smul_eq_mul,h,inv_mul_cancel₀ hd]

omit E hr in
/-- The compact stabilizer acts trivially in this real power model. -/
theorem unit_section : ∃ v, ∀ a, S.compact v a = 1 := by
  apply SiegelCharacter.compact_constant S continuous_const _ 1
  intro p
  rw [hn,Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

include S in
/-- The constant belongs to the annihilator of every proper closed
invariant subspace. Cyclicity and separation then imply simplicity. -/
theorem simple {M : Submodule ℂ L.X} (hM : SiegelResidual.Subrepresentation L.τ M) :
    M = ⊥ ∨ M = ⊤ := by
  by_cases hm : M = ⊤
  · exact Or.inr hm
  obtain ⟨v,hv⟩ := unit_section S hn
  let N : Invariant L.τ := ⟨M,hM⟩
  let T := (self_source S).ann N
  have h : v ∈ T.val := by
    apply (self_source S).mem_ann.mpr
    intro x hx
    change (∫ a, S.compact x a * S.compact v a ∂R.dk) = 0
    simp only [hv,mul_one,← SiegelCharacter.average_apply]
    exact average_zero E S hn hr hM hm hx
  have ht : T.val = ⊤ := cyclic E S hn hr T.prop h hv
  refine Or.inl (eq_bot_iff.mpr ?_)
  intro x hx
  change x = 0
  apply (self_source S).paired.left
  intro y
  have hy : y ∈ T.val := by rw [ht]; exact Submodule.mem_top
  exact (self_source S).mem_ann.mp hy _ hx

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
