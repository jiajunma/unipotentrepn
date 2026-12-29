import CombUnipotent.Homogeneous.FixedBase

/-! # Proposition 4.10 inside the complexified group of equivariant bundles -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

variable (h : MatchesPaint C p)

theorem geometricTerms_free : MYD.MultiplicityFree (fixedMarks h.1 _ (geometricTerms h)) := by
  rw [geometricTerms_marks]
  exact paint_multiplicity p

theorem geometricTerms_one : ∀ z ∈ (geometricTerms h).support, geometricTerms h z = 1 :=
  fixedMarks_one h.1 (geometricTerms_free h)

theorem geometricTerms_distinct :
    Set.InjOn (fixedOrbit (xs := paintShape p) h.1)
      (↑(geometricTerms h).support : Set (Factors C p)) :=
  fixedOrbit_injective h.1 (geometricTerms_free h)

theorem geometricCycle_sum :
    geometricCycle h = ∑ z ∈ (geometricTerms h).support, z.val := by
  rw [geometricCycle,fixedValue_sum]
  exact Finset.sum_congr rfl fun z hz ↦ by rw [geometricTerms_one h z hz,one_smul]

theorem geometricTerms_disjoint :
    (↑(geometricTerms h).support : Set (Factors C p)).PairwiseDisjoint (fixedBase h.1) :=
  fixedBase_disjoint h.1 (geometricTerms_free h)

/-- Construction, Proposition 4.10. Each term is an actual admissible
orbit datum of (4.8). Its support is the indicated complex matrix orbit. -/
theorem proposition_4_10 :
    geometricCycle h ≠ 0 ∧
    ∃ S : Finset (classicalAOD (dataCover C p.kind) (paintShape p)), S.Nonempty ∧
      geometricCycle h = ∑ z ∈ S, z.val ∧
      (↑S : Set (Factors C p)).PairwiseDisjoint (fixedBase h.1) ∧
      ∀ z ∈ S, (fixedBase h.1 z).Nonempty ∧
        ∀ y ∈ fixedBase h.1 z, y ∈ C.p ∧ HasColumns y (paintShape p) :=
  ⟨geometricCycle_ne h,(geometricTerms h).support,Finsupp.support_nonempty_iff.mpr
    (geometricTerms_ne h),geometricCycle_sum h,geometricTerms_disjoint h,
    fun z _ ↦ ⟨fixedBase_nonempty h.1 z,fun _ hy ↦ fixedBase_mem h.1 hy⟩⟩

end BMSZ.Homogeneous
