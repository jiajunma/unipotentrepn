import CombUnipotent.Theory.SiegelGeneratorChart

/-! # The pointwise compact-picture formula with the normalized exponent -/

noncomputable section

namespace BMSZ.Theory.SiegelGenerator
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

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

namespace Chart
variable (G : Chart S Q n)

/-- The target of the real noncompact derivative. The ratio of the
two matrix blocks differentiates to the compact tangent
$B^\sharp Z-Z^\sharp B$. -/
def velocity (B : Matrix ι ι ℂ) (v : L.X) (a : R.native.K) : ℂ :=
  n * Q.coordinate (G.Z a) B * S.compact v a +
    S.compact (G.D (Q.sharp B * G.Z a - Q.sharp (G.Z a) * B) v) a

def bracket (B : Matrix ι ι ℂ) : Module.End ℂ L.X :=
  G.calculus.casimir * G.M B - G.M B * G.calculus.casimir -
    (offset b : ℂ) • G.M B

theorem formula (B : Matrix ι ι ℂ) (v : L.X) (a : R.native.K) :
    S.compact (G.bracket B v) a = 2 * G.velocity B v a := by
  let f := ((ContinuousMap.evalCLM ℂ a).comp S.compact).toLinearMap
  have he := G.calculus.evaluated B (G.Z a) v f (fun T w ↦ G.scalar T w a)
  change S.compact (G.calculus.gradient B v) a =
    2 * S.compact (G.D (Q.sharp (G.Z a) * B - Q.sharp B * G.Z a) v) a at he
  have hb : G.bracket B = (2*n:ℂ) • G.M B - G.calculus.gradient B :=
    G.calculus.commutator G.rank B
  rw [hb,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,sub_apply,smul_apply,
    G.scalar,he,velocity,← neg_sub (Q.sharp B * G.Z a),map_neg,LinearMap.neg_apply,map_neg,
    neg_apply,smul_eq_mul]
  ring

theorem add (X Y : Matrix ι ι ℂ) :
    G.bracket (X + Complex.I • Y) = G.bracket X + Complex.I • G.bracket Y := by
  simp only [bracket,map_add,map_smul,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_sub]
  module

end Chart

end BMSZ.Theory.SiegelGenerator
