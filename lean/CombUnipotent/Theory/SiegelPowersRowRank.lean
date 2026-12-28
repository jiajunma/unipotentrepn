import CombUnipotent.Theory.SiegelPowersRowLine

/-! # Recover the grading signatures and the precise compact rank -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers.Signatures
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
  (hs : P.s = .B ∨ P.s = .D ∨ P.s = .Cstar) (i j : Cases P.s P.xs)

theorem size : i.val.1.1 + i.val.1.2 = P.xs.sum :=
  (test_data (q := P.q) P.setup.part P.setup.star_even (Submodule.zero_mem _) i.prop).1

theorem source_signature : (P.family.S i).space.gradingSignature = i.val.1 :=
  (P.family.S i).native.matched.signature.trans (P.family.signs i)

include hs

theorem ordinary : i.val.2 = false :=
  SiegelFrobenius.untwisted P i (hs.imp_right (Or.imp_right Or.inl))

theorem untwist (a : P.R.native.K) : (P.family.χ i).val a.val = 1 := by
  rw [P.twist,ordinary P hs i]
  rfl

theorem value (a : P.R.native.K) :
    vacuum (P.family.d i) a.val = weight P.family i a := by
  change _ = (P.family.χ i).val a.val * vacuum (P.family.d i) a.val
  rw [untwist P hs i,one_mul]

theorem test (j : Cases P.s P.xs) {v : Model (P.family.n i)}
    (h : ∀ a : P.R.native.K, twisted (P.family.d i) (P.family.χ i) a.val v =
      weight P.family j a • v) (a : P.R.native.K) :
    (Symplectic.target (P.family.d i).ambient).act a.val v = weight P.family j a • v := by
  have e := h a
  change (P.family.χ i).val a.val •
    (Symplectic.target (P.family.d i).ambient).act a.val v = _ at e
  rwa [untwist P hs i,one_smul] at e

theorem grading : P.R.space.d = -1 := by
  let k := P.factors.k
  rw [P.R.native.matched.d,Analysis.Polar.Lie.grading]
  rcases hs with h|h|h
  · rw [SiegelLift.metaplectic P.family k h]
  · rw [SiegelBoundary.real_kind (F := P.family) k h]
  rw [SiegelRankOne.large h k P.family]

theorem rank : P.R.space.gradingSignature.1 =
    if P.s = .Cstar then P.xs.sum else P.xs.sum - 1 := by
  let k := P.factors.k
  have h := P.family.split P.setup (Submodule.zero_mem _) k
  rw [P.R.native.matched.signature]
  change P.R.sig.p = _
  rw [(P.family.d k).signature.left,h.left,← add_assoc,add_comm P.A.sig.q]
  refine h.ambient.trans ?_
  rw [ActualMargins.half,P.family.kind,SiegelVacuum.size P.setup k P.family]
  rcases hs with h|h|h <;> simp [h]

end BMSZ.Theory.SiegelPowers.Signatures
