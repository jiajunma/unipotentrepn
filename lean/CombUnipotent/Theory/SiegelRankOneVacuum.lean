import CombUnipotent.Theory.SiegelRankOneSigns

/-! # The determinant types of the actual full theta quotients -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open QuotientDual StarExact Family Family.SiegelFactors
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul
variable {s : Kind} {xs : DualPart} (hc : s = .Cstar) (hk : xs.sum = 2)
  (i : Cases s xs)
variable {A U R : ClassicalGroup} {q : Signs} (F : ClassicalGroup.Family A U R s xs q)

/-- The compact determinant of the grading chosen by the ambient diagram. -/
def det (R : ClassicalGroup) (a : R.native.K) : ℂ :=
  gradeDet R.native.defining a.val

def vector (F : ClassicalGroup.Family A U R s xs q) (i : Cases s xs) : F.space i :=
  (relations (Symplectic.source (F.d i).ambient)).mkQ (SiegelVacuum.vector (F.n i))

theorem nonvanishing (hs : Setup s xs q) : vector F i ≠ 0 := by
  intro he
  apply SiegelVacuum.detects _ (SiegelVacuum.upper hs i F) (F.phase i)
  rw [SiegelVacuum.upper_kernel hs i F]
  exact (Submodule.Quotient.mk_eq_zero _).mp he

def Plain : Prop := ∀ j, (F.χ j).val = 1

variable {F} (ht : Plain F)

include ht in
theorem action (g : R.G) : F.action i g = trivialAction (F.d i).ambient g := by
  rw [Family.action,StarExact.weighted,ht,MonoidHom.one_apply,one_smul]

include ht in
theorem irreducible : Positive.Irreducible (fun g ↦ (F.action i g).toLinearMap) := by
  simp_rw [action i ht]
  exact F.simple i

theorem plain (P : SiegelProblem) (h : P.s = .Cstar) (hn : P.xs.sum = 2) : Plain P.family := by
  intro j
  rw [P.twist,untwisted h hn j]
  rfl

include hc hk ht in
theorem determinant (k : R.native.K) :
    F.action i k.val (vector F i) = det R k ^ sign (direction i) • vector F i := by
  rw [action i ht]
  have hw := (Fock.vacuum_line (F.d i).D₀ (h := k.val) (g := 1) k.prop
    (Kernel.compact _).one_mem).1
  have hχ : SiegelSeed.vacuum (F.d i) k.val = det R k ^ sign (direction i) := by
    rw [SiegelSeed.compact_value _ (F.phase i) k.prop,
      (F.phase i).large.standard.line.det (.inr (large hc i F)) _ k.prop,signed hc hk]
    rfl
  change trivialFull (F.d i).ambient k.val (vector F i) = _
  rw [vector,trivialFull,residual_mk,SiegelVacuum.vector_eq]
  change (relations (Symplectic.source (F.d i).ambient)).mkQ
    (((F.d i).ambient.atPoint (k.val,1)).op (Vacuum.vector (F.n i))) = _
  rw [hw,map_smul,← hχ]
  rfl

end BMSZ.Theory.SiegelRankOne
