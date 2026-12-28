import CombUnipotent.Theory.SiegelVacuumRows
import CombUnipotent.Analysis.IntegralCycleFamilyLowerFirst

/-! # The zero signature gives the volume of the trivial source -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type}
  (Z : F.Residue I) (hs : Setup s xs q) (i : Cases s xs) (hc : s = .Cstar) (j : I)
variable (hk : xs.sum = 2)
include hk

include hs hc i j Z in
theorem source_dim : A.sig.dim = 0 :=
  Nat.eq_zero_of_le_zero ((Moment.Cycle.Stabilizer.FamilyBounds.Lower.room Z hs hc i j).trans
    (SiegelCharacter.lower_dim Z hk j).le)

include hs hc i j Z in
theorem source_trivial : Subsingleton A.G := by
  have hd : Module.finrank ℂ A.V = 0 := by
    rw [← A.space.gradingSignature_sum,A.native.matched.signature]
    exact source_dim Z hs i hc j hk
  have := Module.finrank_zero_iff.mp hd
  refine ⟨fun x y ↦ ?_⟩
  apply (F.phase i).source.linear (by rw [(F.d i).src,F.kind,hc]; decide)
  apply A.matrix.rep.injective
  exact Subtype.ext (LinearEquiv.ext (fun _ ↦ Subsingleton.elim _ _))

theorem value (g : (Z.H j).G) : overlap (Z.d j) g = 1 := by
  have := SiegelCharacter.lower_group Z hk j
  rw [overlap_eq,Oscillator.vacuum_eq,Subsingleton.elim g 1,
    show ((1:R.G),(1:(Z.H j).G)) = 1 from rfl,(Z.d j).ambient.one,Heisenberg.unit]

theorem volume :
    average (Z.d j) (lower Z hs i hc j) (vector (Z.n j)) (vector (Z.n j)) =
      ((Z.H j).dg.real Set.univ : ℂ) := by
  rw [integral]
  simp_rw [value Z j hk,integral_const,Complex.real_smul,mul_one]

theorem kernel_zero :
    (average (Z.d j) (lower Z hs i hc j)).ker = ⊥ := by
  rw [lower_kernel Z hs i hc j (SiegelCharacter.lower_irr Z hk j),
    SiegelCharacter.lower_relations Z hk j]

end BMSZ.Theory.SiegelVacuum
