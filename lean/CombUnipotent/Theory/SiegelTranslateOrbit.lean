import CombUnipotent.Theory.SiegelTranslateBlocks

/-! # All component-preserving right translations of the minor coefficients -/

noncomputable section

namespace BMSZ.Theory.SiegelTranslate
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

variable {m : ℕ} {Q : Form (Fin m) b}
  (E : SiegelWitt.Basis u Q) (a : E.Actions S)
  (hr : Fintype.card (Fin m) = if b then 2*n else 2*n+1)
  {χ : R.native.K →* ℂ} {C : Components L χ}
  (d : (E.chart a hr).Derivatives) (h : (E.chart a hr).Branch C)

theorem multiplier (k : R.native.K) (T : Matrix (Fin m) (Fin m) ℂ) :
    Multiplier S ((E.chart a hr).operators d h) (fun c ↦ Q.coordinate (E.Z (c*k)) T) := by
  refine ⟨a.M (transport E k T),⟨transport E k T,rfl⟩,fun v c ↦ ?_⟩
  rw [a.scalar,← coordinate]

def translation (k : R.native.K) (hk : χ k = 1) : ((E.chart a hr).columns d h).Translation where
  k := k
  kernel := hk
  direct v j hj := by
    let v' : Fin m := v
    let l := (E.chart a hr).extends_to j hj
    let i : Fin m := ⟨j,l⟩
    have hm := multiplier E a hr d h k (Q.sharp (SiegelGenerator.unit i v'))
    simp only [Q.entry] at hm
    change Multiplier S ((E.chart a hr).operators d h) (fun c ↦ (E.chart a hr).extend (c*k) v' j)
    simp only [(E.chart a hr).entry _ v' j l]
    exact hm
  adjoint v j hj := by
    let v' : Fin m := v
    let l := (E.chart a hr).extends_to j hj
    let i : Fin m := ⟨j,l⟩
    have hm := multiplier E a hr d h k (SiegelGenerator.unit v' i)
    simp only [Q.barred (E.real _).compatible] at hm
    change Multiplier S ((E.chart a hr).operators d h) (fun c ↦ conj ((E.chart a hr).extend (c*k) v' j))
    simp only [(E.chart a hr).entry _ v' j l]
    exact hm

theorem orbit (x : Fin n → ℕ) (N : ℕ) :
    let G := (E.chart a hr).columns d h
    Set.range (G.orbit x N) = {f | ∃ k : R.native.K, χ k = 1 ∧
      ∃ r, f = fun c ↦ G.basis x N r (c*k)} := by
  intro G
  ext f
  constructor
  · rintro ⟨⟨t,r⟩,rfl⟩
    exact ⟨t.k,t.kernel,r,rfl⟩
  rintro ⟨k,hk,r,rfl⟩
  exact ⟨⟨translation E a hr d h k hk,r⟩,rfl⟩

end BMSZ.Theory.SiegelTranslate
