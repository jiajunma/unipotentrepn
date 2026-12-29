import CombUnipotent.AC.TwistDegree

/-! # Action on symbols and principal equations in arbitrary coordinates -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen.InductionStep

variable [FiniteDimensional ℂ V]

variable (g : Q.isometryGroup)

/-- Choose any lift through the fixed system of redundant coordinates. -/
def rename (i : Coordinate (pbw Q).V) : Coordinate (pbw Q).V :=
  ((coordinates (pbw Q)).choose_spec (first g ((coordinates (pbw Q)).choose i))).choose

theorem choose_rename (i : Coordinate (pbw Q).V) :
    (coordinates (pbw Q)).choose (rename g i) =
      first g ((coordinates (pbw Q)).choose i) :=
  ((coordinates (pbw Q)).choose_spec _).choose_spec

theorem same_action (i : Coordinate (pbw Q).V) (n : ℕ) (u : algebra Q)
    (_ : u ∈ (filtration (pbw Q)).space n) :
    twist g ((filtration (pbw Q)).act i u) -
      (filtration (pbw Q)).act (rename g i) (twist g u) ∈
      (filtration (pbw Q)).space (0+n) := by
  change twist g (((coordinates (pbw Q)).choose i).val * u) -
    ((coordinates (pbw Q)).choose (rename g i)).val * twist g u ∈ _
  rw [choose_rename,map_mul]
  exact (show twist g ((coordinates (pbw Q)).choose i).val * twist g u -
      twist g ((coordinates (pbw Q)).choose i).val * twist g u ∈
      (filtration (pbw Q)).space (0+n) by rw [sub_self]; exact Submodule.zero_mem _)

theorem unit_symbol :
    (degree_zero g).graded (identity_symbol (pbw Q)) = identity_symbol (pbw Q) := by
  rw [identity_symbol,Shift.term]
  exact congrArg ((filtration (pbw Q)).term 1) (Subtype.ext (map_one (twist g)))

theorem renames_equations (J : TwoSidedIdeal (algebra Q)) {p : Poly (pbw Q).V}
    (hp : p • identity_symbol (pbw Q) ∈ graded_ideal (pbw Q) (translate g J).asIdeal) :
    MvPolynomial.rename (rename g) p • identity_symbol (pbw Q) ∈
      graded_ideal (pbw Q) J.asIdeal := by
  let h := degree_zero g
  have he := h.polynomial (rename g) (same_action g) p (identity_symbol (pbw Q))
  rw [unit_symbol] at he
  rw [← he]
  let S := filtration (pbw Q)
  change p • identity_symbol (pbw Q) ∈
    firstTerms S ((translate g J).asIdeal.restrictScalars ℂ) at hp
  obtain ⟨z,hz,hp⟩ := hp
  rw [← hp,h.mk]
  refine ⟨h.sections z,fun n ↦ ?_,rfl⟩
  exact (mem_translate g J _).mp (hz (n-0))

end BMSZ.AC.Isometry
