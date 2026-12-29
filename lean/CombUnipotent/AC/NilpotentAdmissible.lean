import CombUnipotent.AC.TestCutoff
import CombUnipotent.AC.TestCovariants
import CombUnipotent.AC.Upper

/-! # Algebraic compact multiplicity from nilpotent support -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open scoped Classical

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}

namespace HC

variable {F : Layers V X} {M : HC s X}

theorem finiteTypes_of_nil (hF : Good F M.K) (ha : ∀ a, F.act a = M.D (direction Q a))
    (h : ∀ x ∈ Symbols.support Q F.Gr, IsNilpotent x) : FiniteTypes M.K := by
  have := M.noetherian hF ha
  obtain ⟨m,hm⟩ := Symbols.power_of_nil (Symbols.on_slice ha) h
  apply CompactTest.cutoff hF ha
  exact finiteTypes_iff.mpr fun τ ↦ CompactTest.finite (M.compatible hF ha) τ hm

/-- All compact tests, including nonalgebraic tests and modules of mixed parity. -/
theorem nilpotent_admissible (s : Cover G Q) : NilpotentAdmissible s := by
  intro _ X _ _ M F hF ha hn Y _ _ _ τ
  exact finiteTypes_iff.mp (finiteTypes_of_nil hF ha hn) τ

end HC

end BMSZ.AC
