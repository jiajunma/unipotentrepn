import CombUnipotent.Theory.SiegelInvariantDerivative

/-! # Centrality and propagation from one nonzero coefficient -/

noncomputable section

namespace BMSZ.Theory.SiegelInvariant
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
open SiegelMinor
open SiegelTranslate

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

variable (G : Chart S Q n) (he : G.Z = E.Z) (hs : Regular G) (k : R.native.K)

include he hs

theorem commute (v) :
    G.calculus.casimir (L.τ k.val v) = L.τ k.val (G.calculus.casimir v) := by
  have ht : G.calculus.total (L.τ k.val v) = L.τ k.val (G.calculus.total v) := by
    conv_rhs => rw [← total (E.down k) G.calculus]
    simp only [Calculus.total,LinearMap.sum_apply,mul_apply_eq_comp,Chart.calculus,
      differential E G he hs k _ (Q.skew _ _),map_sum]
  rw [Calculus.casimir,LinearMap.smul_apply,LinearMap.smul_apply,ht,map_smul]

theorem equivariant (χ : R.native.K →* ℂ) : Equivariant L χ G.calculus.casimir :=
  fun k _ v ↦ commute E G he hs k v

variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}

theorem propagate (h : TypeOf L χ V) {d : ℤ} {v : L.X} (hv : v ∈ V)
    (hn : v ≠ 0) (hd : G.calculus.casimir v = (d:ℂ) • v) :
    scalar G.calculus.casimir V d := by
  let W := V ⊓ Module.End.eigenspace G.calculus.casimir (d:ℂ)
  have hw : StableUnder L χ W := by
    intro k hk w hp
    refine ⟨?_,Module.End.mem_eigenspace_iff.mpr ?_⟩
    · exact h.stable k hk _ hp.1
    rw [commute E G he hs,Module.End.mem_eigenspace_iff.mp hp.2,map_smul]
  have hx : W ≠ ⊥ := W.ne_bot_iff.mpr ⟨v,⟨hv,Module.End.mem_eigenspace_iff.mpr hd⟩,hn⟩
  exact fun _ hy ↦ Module.End.mem_eigenspace_iff.mp (h.simple W inf_le_left hw hx hy).2

end BMSZ.Theory.SiegelInvariant
