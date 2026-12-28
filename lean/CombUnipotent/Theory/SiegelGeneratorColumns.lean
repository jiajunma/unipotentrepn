import CombUnipotent.Theory.SiegelGeneratorInterchange

/-! # The actual standard multipliers and unitary contraction -/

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
variable {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {m n : ℕ} {Q : Form (Fin m) b}

namespace Chart
variable (G : Chart S Q n) {χ : R.native.K →* ℂ} {C : Components L χ}
  (d : G.Derivatives) (h : G.Branch C)

def extend (a : R.native.K) : Matrix (Fin m) ℕ ℂ :=
  Matrix.of fun r j ↦ if hj : j < m then G.Z a r ⟨j,hj⟩ else 0

include G in
theorem extends_to (j : ℕ) (hj : j < n) : j < m := by
  have hr := G.rank
  rw [Fintype.card_fin] at hr
  split at hr <;> omega

theorem entry (a : R.native.K) (r : Fin m) (j : ℕ) (hj : j < m) :
    G.extend a r j = G.Z a r ⟨j,hj⟩ := by
  rw [extend,Matrix.of_apply,dite_eq_left hj]

theorem orthogonal (a : R.native.K) (r : ℕ) (hr : r < n) (j : ℕ) (hj : j ≤ r) :
    ∑ v, conj (G.extend a v r) * G.extend a v j = if r = j then 1 else 0 := by
  have hi := G.extends_to r hr
  have hk := G.extends_to j (hj.trans_lt hr)
  have he := congrArg (fun z : Matrix (Fin m) (Fin m) ℂ ↦ z ⟨r,hi⟩ ⟨j,hk⟩) (G.unitary a)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Fin.mk.injEq] at he
  simp only [G.entry a _ _ hi,G.entry a _ _ hk]
  exact he

def columns : SiegelMinor.Columns S (G.operators d h) n where
  rows := m
  g := G.extend
  orthogonal := G.orthogonal
  direct := by
    intro v j hj
    let i : Fin m := ⟨j,G.extends_to j hj⟩
    refine ⟨_,⟨Q.sharp (unit i v),rfl⟩,fun w a ↦ ?_⟩
    simp only [G.scalar,Q.entry,G.entry a v j (G.extends_to j hj),i]
  adjoint := by
    intro v j hj
    let i : Fin m := ⟨j,G.extends_to j hj⟩
    refine ⟨_,⟨unit v i,rfl⟩,fun w a ↦ ?_⟩
    simp only [G.scalar,Q.barred (G.compatible a),G.entry a v j (G.extends_to j hj),i]

end Chart

end BMSZ.Theory.SiegelGenerator
