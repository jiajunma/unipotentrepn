import CombUnipotent.Theory.GoodIntegralOscillatorMetric
import CombUnipotent.Analysis.OpenCellCompactTenInstances
import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Analysis.OpenCellCompactCanonicalCharacter

/-! # Haar modulus of a normalizing character gives the compact change of variables -/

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

open Analysis.OpenCell.Compact Analysis.Cutoff
open scoped NNReal ENNReal

attribute [local instance] dk_left dk_inv locally σfinite inv

variable {P : Subgroup R.G} {α : P →* ℂ}

/-- A parabolic character in a unitary normalized principal series.
Only its squared modulus and the compact decomposition are needed. -/
structure Flag (R : ClassicalGroup) {P : Subgroup R.G} (α : P →* ℂ) : Prop where
  closed : IsClosed (P : Set R.G)
  decompose : ∀ g : R.G, ∃ p : P, ∃ k, g = p.val * R.native.K.subtype k
  cont : Continuous α
  haar : ∀ (dp : Measure P) [dp.IsHaarMeasure], ∀ t : P, ∀ f : P → ℝ≥0∞, Measurable f →
    (∫⁻ p, f (p*t) ∂dp) = ((‖α t‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ p, f p ∂dp

theorem Flag.jacobian (h : Flag R α) (g : R.G) :
    ∃ b : Change R.dk, ∃ t : R.native.K → P, ∀ k : R.native.K,
      k.val * g = (t k).val * (b.move k).val ∧
      α (t k) * conj (α (t k)) = (b.jac k : ℂ) := by
  have : LocallyCompactSpace P := h.closed.locallyCompactSpace
  let dp : Measure P := Measure.haar
  let : SecondCountableTopology P :=
    inferInstanceAs (SecondCountableTopology (P : Set R.G))
  let : MeasurableSpace (R.G ⧸ P) := _root_.borel _
  have : BorelSpace (R.G ⧸ P) := ⟨rfl⟩
  have : T2Space (R.G ⧸ P) := Iwasawa.hausdorff h.closed
  have : R.dg.IsMulRightInvariant := R.right
  obtain ⟨δ,hδ,he⟩ := Iwasawa.canonical (c := α * α) h.closed continuous_subtypeVal
    h.decompose (h.cont.mul h.cont)
  have hd (t : P) : δ t = ‖α t‖₊ ^ 2 := by
    rw [he,MonoidHom.mul_apply,nnNorm_mul,pow_two]
  have hm : Iwasawa.Modulus δ dp := by
    intro t f hf
    rw [hd]
    exact h.haar dp t f hf
  let M := hδ.model hm R.dk R.dg
  obtain ⟨b,hb⟩ := M.jacobian g
  let t := fun k ↦ (⟨_,(M.quotient _ _).mp (hb k).1.symm⟩ : P)
  refine ⟨b,t,fun k ↦ ?_⟩
  have hf : R.native.K.subtype k * g = (t k).val * R.native.K.subtype (b.move k) :=
    (inv_mul_cancel_right _ _).symm
  refine ⟨hf,?_⟩
  rw [(hb k).2,hf,M.covariant _ (t k).prop,M.one,mul_one,hd,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,NNReal.coe_pow]
  rfl

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
