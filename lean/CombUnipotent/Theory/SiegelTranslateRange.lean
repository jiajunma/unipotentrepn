import CombUnipotent.Theory.SiegelTranslateCenter

/-! # Special orthogonal translations suffice on the positive component -/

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

theorem coefficient {k k' : R.native.K} (hk : χ k' = χ k)
    (he : ∀ c, E.Z (c*k') = E.Z (c*k)) (x : Fin n → ℕ) (N : ℕ) (r) (c : R.native.K) :
    ((E.chart a hr).columns d h).basis x N r (c*k') =
    ((E.chart a hr).columns d h).basis x N r (c*k) := by
  have hg : ((E.chart a hr).columns d h).g (c*k') = ((E.chart a hr).columns d h).g (c*k) := by
    change (E.chart a hr).extend (c*k') = (E.chart a hr).extend (c*k)
    have hz : (E.chart a hr).Z (c*k') = (E.chart a hr).Z (c*k) := he c
    rw [Chart.extend,Chart.extend,hz]
  rw [Columns.basis,Columns.basis,hg,SiegelComponent.mask,SiegelComponent.mask,
    map_mul χ,map_mul χ,hk]

theorem proper {C : Components L (determinant R)}
    (h : (E.chart a hr).Branch C) (hm : Odd (Fintype.card (Fin m))) (x : Fin n → ℕ) (N : ℕ) :
    let G := (E.chart a hr).columns d h
    Set.range (G.orbit x N) = {f | ∃ k : R.native.K, (positive E k).det = 1 ∧
      (negative E k).det = 1 ∧ ∃ r, f = fun c ↦ G.basis x N r (c*k)} := by
  intro G
  refine (orbit E a hr d h x N).trans ?_
  ext f
  constructor
  · rintro ⟨k,hk,r,rfl⟩
    obtain ⟨k',hp,hn,he⟩ := special E k hm hk
    have ht : determinant R k' = determinant R k := by
      rw [hk,kernel E k',hp,hn]
    exact ⟨k',hp,hn,r,funext fun c ↦ (coefficient E a hr d h ht he x N r c).symm⟩
  rintro ⟨k,hp,hn,r,rfl⟩
  exact ⟨k,(kernel E k).mpr (hp.trans hn.symm),r,rfl⟩

theorem all {C : Components L 1}
    (h : (E.chart a hr).Branch C) (x : Fin n → ℕ) (N : ℕ) :
    let G := (E.chart a hr).columns d h
    Set.range (G.orbit x N) = {f | ∃ k : R.native.K, ∃ r, f = fun c ↦ G.basis x N r (c*k)} := by
  intro G
  refine (orbit E a hr d h x N).trans ?_
  ext f
  simp [G]

end BMSZ.Theory.SiegelTranslate
