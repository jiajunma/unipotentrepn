import CombUnipotent.Analysis.IntegralCompactFactors

/-! # The geometric domain is independent of the good filtration -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {U H I : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [Group H] [Fintype I] {t : H →* (U →L[ℂ] U)} {P : Paths V H I} {i : K →* H}
  {F : Layers V U}
  (hF : Layers.Good P i t F)
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [dk.IsMulRightInvariant] (c : RealMatrix s ρ) (ht : Layers.Admits dk i t)

open BMSZ.Orbit OrbitFibre.Polarized

def Covariant (s : PolarOrbit.Cover G Q) (ρ : K →* G) (P : Paths V H I)
    (i : K →* H) (t : H →* (U →L[ℂ] U)) :=
  ∀ (D : Differential P t) k a x,
    t (i k) (D.act a x) =
      D.act (Moment.conjugate (s.rep (ρ k)⁻¹) a) (t (i k) x)

variable [FiniteDimensional ℂ V] (hl : LinearPaths P) (he : Covariant s ρ P i t)
include c ht hl he

theorem graded_extension (hm : Factors s ρ i t) : Cycle.Extends s ρ hF.compact := by
  obtain ⟨A,hA⟩ := symbol_linear hF hl
  refine extend_graded c.covers A hA (onAll hF) ?_ (graded_continues hF c ht hm)
  obtain ⟨D,hD⟩ := hF.differential
  have hd (k a x) : t (i k) (F.act a x) =
      F.act (Moment.conjugate (s.rep (ρ k)⁻¹) a) (t (i k) x) := by
    rw [← hD,he D]
  exact hF.semilinear hd

theorem valid_transfer {A : Layers V U} (hA : Layers.Good P i t A) {xs : DualPart}
    (hv : Cycle.Valid s ρ xs hF.compact) : Cycle.Valid s ρ xs hA.compact := by
  have := ht.dual
  obtain ⟨_,⟨n,hn⟩,hd⟩ := Cycle.valid_iff.mp hv
  have hj := Layers.compare_nilpotent (hA.act_eq hF) hn hA hF
  exact Cycle.valid_iff.mpr ⟨graded_noetherian hA,hj,
    graded_extension hA c ht hl he (factors_of_extension hF c ht hd)⟩

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
