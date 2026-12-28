import CombUnipotent.Theory.SiegelPrincipalWordUpper

/-! # The leading product as a nonzero vector of the given section space -/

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

def rows (hm : 0 < m) (_ : ℕ) (r : ℕ) : Fin m := if hr : r < m then ⟨r,hr⟩ else ⟨0,hm⟩

theorem leading (hm : 0 < m) (a : R.native.K) (r : ℕ) (hr : r ≤ m) (j : ℕ) :
    block (G.extend a) r (rows hm j) = corner hr (G.Z a) := by
  ext i k
  have hi : i.val < m := i.isLt.trans_le hr
  have hk : k.val < m := k.isLt.trans_le hr
  change G.extend a (rows hm j i.val) k.val = _
  rw [rows,dite_eq_left hi,G.entry _ _ _ hk]
  rfl

theorem word (hm : 0 < m) (hn : n ≤ m) (a : R.native.K) (x : Fin n → ℕ) (N : ℕ) :
    SiegelMinor.word (G.extend a) (rows hm) x N = polynomial hn x N (G.Z a) := by
  apply Finset.prod_congr rfl
  intro j _
  rw [minor,leading G hm _ _ ((bound x j).trans hn)]

theorem realize (t : (G.columns d h).Translation) (ht : t.k = 1)
    (hm : 0 < m) (hn : n ≤ m) (hz : G.Z 1 = 1)
    (hv : (G.columns d h).shape x V) (hb : ∀ i, x i ≤ N) :
    ∃ v ∈ V, v ≠ 0 ∧ Represents G χ v (polynomial hn x N) := by
  obtain ⟨v,hmv,he⟩ := (G.columns d h).member hv hb t (rows hm)
  have hu : Represents G χ v (polynomial hn x N) := by
    intro a
    have he' := congrFun he a
    change S.compact v a = SiegelComponent.mask χ (a * t.k) *
      SiegelMinor.word (G.extend (a * t.k)) (rows hm) x N at he'
    rw [ht,mul_one,word G hm hn] at he'
    exact he'
  refine ⟨v,hmv,?_,hu⟩
  intro e
  have hx := hu 1
  rw [e,map_zero,hz,identity,SiegelComponent.mask,map_one χ] at hx
  change (0:ℂ) = _ at hx
  norm_num at hx

end BMSZ.Theory.SiegelPrincipalWord
