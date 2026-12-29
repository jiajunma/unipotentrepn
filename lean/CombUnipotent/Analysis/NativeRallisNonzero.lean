import CombUnipotent.Analysis.NativeRallisDensity
import CombUnipotent.Analysis.NativeRallisCompression
import CombUnipotent.Theory.GoodIntegralOscillatorCWNative

/-!
# Nonvanishing of the finite rank character on every admitted simple action
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke

theorem trivial_of_no_cover (a : Object R A) (h : ¬ Nonempty R.CoverData) :
    Subsingleton A.V := by
  induction a with
  | base _ m => exact m.trivial h
  | @sub A _ N _ _ ih =>
    exact ⟨fun _ _ ↦ Subtype.ext (ih.elim _ _)⟩
  | @quotient A _ N _ _ ih =>
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨v,rfl⟩ := N.mkQ_surjective x
    obtain ⟨w,rfl⟩ := N.mkQ_surjective y
    exact congrArg N.mkQ (ih.elim v w)

theorem evaluation_detects (d : R.CoverData) (a : Admitted R A)
    (x : A.V) (h : ∀ f : tests R, (evaluation a f).op x = 0) : x = 0 := by
  have := a.1.dual
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have hc : Continuous fun g ↦ L (A.act g x) := L.continuous.comp (a.1.strong x)
  have he := separates_one hc d (fun f ↦ by
    rw [← (evaluation a f).value x L,h f,map_zero])
  simpa using he

/-- There is no admissibility, globalization or trace hypothesis beyond
membership in the concrete category and simplicity. -/
theorem nonzero (R : ClassicalGroup) : Nonzero R := by
  intro A a s e
  have := s.1
  obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
  by_cases hd : Nonempty R.CoverData
  · exact hx (evaluation_detects (Classical.choice hd) a x (fun f ↦ vanishes a s e f x))
  exact hx ((trivial_of_no_cover a.1 hd).elim _ _)

theorem independence_iff_distinct : (characters R).Independent ↔ Distinct R :=
  ⟨fun h ↦ (distinct_nonzero h).1,fun h ↦ independent h (nonzero R)⟩

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
