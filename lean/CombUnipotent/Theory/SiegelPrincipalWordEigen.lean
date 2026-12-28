import CombUnipotent.Theory.SiegelPrincipalWordSection

/-! # Nonzero compact eigenvector in each listed type -/

noncomputable section

namespace BMSZ.Theory.SiegelPrincipalWord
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
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}

variable (G : Chart S Q n) (d : G.Derivatives) (h : G.Branch C)
  {x : Fin n → ℕ} {N : ℕ}

theorem eigen (t : (G.columns d h).Translation) (ht : t.k = 1)
    (hm : 0 < m) (hz : G.Z 1 = 1) (p : Paired Q) (c : Component G χ) :
    SiegelOne.Weight (G.columns d h) := by
  intro x hx V hv
  have hr : m = if b then 2*n else 2*n+1 := by rw [← G.rank,Fintype.card_fin]
  have hn : n ≤ m := by have := rank_le hr; omega
  have hb (i) : x i ≤ ∑ r, x r :=
    Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨v,hv,ne,rep⟩ := realize G d h t ht hm hn hz hv hb
  refine ⟨v,hv,ne,?_⟩
  have hw := rep.vector c (smooth hn x _) x (torus p hn hx hb)
    (fun _ _ hij ↦ raising p hn x _ hij)
  exact hw.eigen p hr

theorem weight (E : SiegelWitt.Basis u Q) (a : E.Actions S)
    (hr : Fintype.card (Fin m) = if b then 2*n else 2*n+1)
    (d : (E.chart a hr).Derivatives) (h : (E.chart a hr).Branch C)
    (hm : 0 < m) (p : Paired Q) (c : Component (E.chart a hr) χ) :
    SiegelOne.Weight ((E.chart a hr).columns d h) :=
  eigen _ d h (SiegelTranslate.translation E a hr d h 1 (map_one χ)) rfl
    hm (SiegelRotation.base E) p c

end BMSZ.Theory.SiegelPrincipalWord
