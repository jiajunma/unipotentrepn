import CombUnipotent.Analysis.IntegralCompactScalar

/-! # Polynomial continuation of finite compact orbits -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
  (c : RealMatrix s ρ) {f : K → ℂ}
variable [FiniteDimensional ℂ V] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
variable {E T : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]

def Extends (s : PolarOrbit.Cover G Q) (ρ : K →* G) (a : K → E) : Prop :=
  ∃ b : G → E, MatrixMap s b ∧ ∀ k, b (ρ k) = a k

omit [FiniteDimensional ℂ V] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem Extends.post {a : K → E} (h : Extends s ρ a) (L : E →ₗ[ℂ] T) :
    Extends s ρ (fun k ↦ L (a k)) := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨_,hb.post L,fun k ↦ congrArg L (he k)⟩

omit [FiniteDimensional ℂ V] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem sum {ι : Type*} (J : Finset ι) {a : ι → K → E} (h : ∀ i, Extends s ρ (a i)) :
    Extends s ρ (fun k ↦ ∑ i ∈ J, a i k) := by
  choose b hb he using h
  exact ⟨_,MatrixMap.sum J hb,fun k ↦ Finset.sum_congr rfl fun i _ ↦ he i k⟩

include dk c in
theorem vector [FiniteDimensional ℂ E] (D : K →* Module.End ℂ E)
    (hc : ∀ x (L : Dual ℂ E), Continuous fun k ↦ L (D k x))
    (he : ∀ k l, s.rep (ρ k) = s.rep (ρ l) → ∀ x, D k x = D l x)
    (x : E) : Extends s ρ (fun k ↦ D k x) := by
  have hm (L : Dual ℂ E) : FiniteKernel (fun k ↦ L (D k x)) := by
    let A : E →ₗ[ℂ] K → ℂ := LinearMap.pi fun k ↦ L.comp (D k)
    apply OpenCell.Kernels.of_finite (Submodule.FG.of_finite (N := A.range))
    intro a
    refine ⟨D a x,funext fun k ↦ ?_⟩
    change L (D k (D a x)) = L (D (k*a) x)
    rw [map_mul]
    rfl
  let b := Module.finBasis ℂ E
  choose q hq eq using fun i ↦ scalar_extension dk c (hc x (b.coord i)) (hm (b.coord i))
    (fun k l h ↦ congrArg (b.coord i) (he k l h x))
  refine ⟨_,MatrixMap.sum Finset.univ (fun i ↦
    (hq i).smul (MatrixMap.constant (b i))),fun k ↦ ?_⟩
  simp only [eq,Basis.coord_apply,b.sum_repr]

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
