import CombUnipotent.Theory.WavefrontFourierLevi

/-! # Trace orthogonality of the radical and the parabolic -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

omit [FiniteDimensional ℂ V] in
theorem trace_zero_of_flag (h : T ∈ C.g) (ht : ∀ x ∈ P, T x ∈ P)
    (hs : X ∈ Levi.strict C P) : LinearMap.trace ℂ V (T * X) = 0 := by
  have hp : ∀ x ∈ C.B.orthogonal P, T x ∈ C.B.orthogonal P := by
    intro x hx y hy
    have hh := h y x
    rwa [hx _ (ht _ hy),zero_add] at hh
  have hn : IsNilpotent (T * X) := by
    refine ⟨3,?_⟩
    ext x
    change T (X (T (X (T (X x))))) = 0
    rw [hs.2.1 _ (ht _ (hs.2.2 _ (hp _ (Levi.strict_range hs _)))),map_zero]
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hn)

theorem trace_zero_block {x y : Chart V} (hx : x ∈ realBlocks hp)
    (hy : y ∈ realRadical C P) : tracePhase x y = 0 := by
  obtain ⟨A,Y,h⟩ := hx.2
  change (LinearMap.trace ℂ V (chart.symm x * chart.symm y)).re = 0
  rw [trace_zero_of_flag hx.1.skew (by rw [h];exact hp.diagonal_stable A Y) hy.1,
    Complex.zero_re]

theorem trace_zero_radical {x y : Chart V} (hx : x ∈ realRadical C P)
    (hy : y ∈ realRadical C P) : tracePhase x y = 0 := by
  change (LinearMap.trace ℂ V (chart.symm x * chart.symm y)).re = 0
  rw [trace_zero_of_flag hx.1.1 (fun z hz ↦ by rw [hx.1.2.1 z hz];exact P.zero_mem) hy.1,
    Complex.zero_re]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
