import CombUnipotent.Analysis.IntegralCompactTerms

/-! # Polynomial continuation of the compact action on the symbols -/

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

include ht c in
omit [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant] [IsFiniteMeasure dk]
  [BorelSpace K] [CompactSpace K] in
theorem term_continuous (n : ℕ) (x : F.space n) (L : Dual ℂ (F.space n)) :
    Continuous (fun k ↦ L (scaled (s.vacuum.comp ρ) (onTerm hF n) k x)) := by
  have := ht.group
  have := ht.poly
  have := ht.separated
  have := hF.finite n
  have hs : Continuous fun k ↦ t (i k) x.val := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (ht.strong x.val).comp continuous_inv
  have hu : Continuous fun k ↦ onTerm hF n k x :=
    hs.subtype_mk (fun k ↦ hF.stable n k _ x.prop)
  exact L.continuous_of_finiteDimensional.comp (c.vacuum.smul hu)

variable [FiniteDimensional ℂ V] (hd : Factors s ρ i t)
include c ht hd

theorem term_continues (n : ℕ) (x : F.space n) :
    Extends s ρ (fun k ↦ scaled (s.vacuum.comp ρ) (onAll hF) k (F.term n x)) := by
  have := hF.finite n
  have hm : ∀ k l, s.rep (ρ k) = s.rep (ρ l) → ∀ y : F.space n,
      scaled (s.vacuum.comp ρ) (onTerm hF n) k y =
        scaled (s.vacuum.comp ρ) (onTerm hF n) l y :=
    fun k l h y ↦ Subtype.ext (hd k l h y.val ((hF.exhausts _).mpr ⟨n,y.prop⟩))
  have he := (vector dk c _ (term_continuous hF c ht n) hm x).post (F.term n)
  simp only [scaled_term] at he
  exact he

theorem graded_continues (x : F.Gr) :
    Extends s ρ (fun k ↦ s.vacuum (ρ k) • onAll hF k x) := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  obtain ⟨N,hN⟩ := z.prop.2
  rw [F.expand z N hN]
  simp only [map_sum,Finset.smul_sum]
  exact sum _ fun n ↦ term_continues hF c ht hd n ⟨z.val n,z.prop.1 n⟩

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
