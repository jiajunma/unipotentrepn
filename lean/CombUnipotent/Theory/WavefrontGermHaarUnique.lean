import CombUnipotent.Theory.WavefrontGermCanonical

/-! # The normalized Haar system is intrinsic to the three input measures -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

theorem haar_unique (d : TraceTests u) (μ ν : ProductMeasure u d) : μ = ν := by
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  let c := μ.dl.haarScalarFactor ν.dl
  have e : μ.dl = c • ν.dl := Measure.isMulLeftInvariant_eq_smul μ.dl ν.dl
  obtain ⟨⟨g,hg⟩,hs,hp,hn⟩ := exists_continuous_nonneg_pos (1 : U.G)
  let f : U.G → ℂ := fun x ↦ g x
  have hf : Continuous f := Complex.continuous_ofReal.comp hg
  have hk : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hs.isCompact
    intro x hx
    apply subset_tsupport g
    intro hy
    exact hx (by simp only [f,show g x = 0 from hy,Complex.ofReal_zero])
  have h₀ : (∫ x, f x ∂U.dg) ≠ 0 := by
    unfold f
    rw [integral_complex_ofReal,Complex.ofReal_ne_zero]
    exact (hg.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hp hn).ne'
  have h := μ.decompose f hf hk
  rw [e] at h
  simp only [integral_smul_nnreal_measure,NNReal.smul_def,integral_smul,
    ← ν.decompose f hf hk] at h
  have hc : c = 1 := by
    apply NNReal.eq
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ h₀
    simpa only [NNReal.coe_one,Complex.ofReal_one,one_mul,Complex.real_smul] using h.symm
  rw [hc,one_smul] at e
  cases μ
  cases ν
  cases e
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
