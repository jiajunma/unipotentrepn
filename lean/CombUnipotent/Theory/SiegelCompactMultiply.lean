import CombUnipotent.Theory.SiegelCompactSections

/-! # The trace multiplier as a linear family of endomorphisms -/

noncomputable section

namespace BMSZ.Theory.SiegelCompact
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

variable (E : SiegelWitt.Basis u Q)

variable (S : ScalarSection u ψ L)

def operator (T : Matrix ι ι ℂ) : End ℂ L.X where
  toFun v := (product E S T v).choose
  map_add' v w := by
    apply S.inj
    ext1 a
    rw [(product E S T (v+w)).choose_spec,map_add,map_add,add_apply,add_apply,
      (product E S T v).choose_spec,(product E S T w).choose_spec,mul_add]
  map_smul' c v := by
    apply S.inj
    ext1 a
    rw [(product E S T (c • v)).choose_spec,map_smul,map_smul,smul_apply,smul_apply,
      (product E S T v).choose_spec,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem scalar (T : Matrix ι ι ℂ) (v : L.X) (a : R.native.K) :
    S.compact (operator E S T v) a = Q.coordinate (E.Z a) T * S.compact v a :=
  (product E S T v).choose_spec a

def multiply : Matrix ι ι ℂ →ₗ[ℂ] End ℂ L.X where
  toFun := operator E S
  map_add' T U := by
    apply LinearMap.ext
    intro v
    apply S.inj
    ext1 a
    rw [LinearMap.add_apply,map_add,add_apply,scalar,scalar,scalar,Form.coordinate,mul_add,
      Matrix.trace_add,add_mul]
    rfl
  map_smul' c T := by
    apply LinearMap.ext
    intro v
    apply S.inj
    ext1 a
    rw [RingHom.id_apply,LinearMap.smul_apply,map_smul,smul_apply,scalar,scalar,
      Form.coordinate,Matrix.mul_smul,Matrix.trace_smul,smul_mul_assoc]
    rfl

end BMSZ.Theory.SiegelCompact
