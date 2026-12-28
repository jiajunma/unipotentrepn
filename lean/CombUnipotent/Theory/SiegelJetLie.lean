import CombUnipotent.Theory.SiegelJetRestriction

/-! # Opposite-root commutators on actual sections -/

noncomputable section

namespace BMSZ.Theory.SiegelJet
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
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}

open scoped Matrix.Norms.Operator
open SiegelHighest
variable {P : Mat m → ℂ} {Z X Y : Mat m}
  {G : Chart S Q n} {v : L.X}

theorem skew (hx : Q.sharp X = -X) (hy : Q.sharp Y = -Y) :
    Q.sharp (SiegelHighest.comm X Y) = -SiegelHighest.comm X Y := by
  rw [SiegelHighest.comm,map_sub,Q.reverse,Q.reverse,hx,hy,neg_mul_neg,neg_mul_neg,neg_sub]

namespace Represents
variable (c : Component G χ) (h : Represents G χ v P) (hp : ContDiff ℂ ∞ P)
include c h hp

theorem bracket (X Y) (hx : Q.sharp X = -X) (hy : Q.sharp Y = -Y) :
    G.D X (G.D Y v) - G.D Y (G.D X v) = G.D (SiegelHighest.comm X Y) v := by
  have hu := (h.differentiate c hp Y hy).differentiate c (smooth Y hp) X hx
  have hv := (h.differentiate c hp X hx).differentiate c (smooth X hp) Y hy
  have hw := h.differentiate c hp _ (skew hx hy)
  apply S.inj
  ext1 a
  rw [map_sub,sub_apply,hu,hv,hw,← mul_sub,lie _ _ _ hp]

theorem vector (x : Fin n → ℕ)
    (hd : ∀ i Z, right (Q.root i i) P Z = weight x i * P Z)
    (hu : ∀ i j, i < j → ∀ Z, right (Q.root i j) P Z = 0) :
    SiegelHighest.Vector G.calculus x v where
  diagonal i := h.scalar _ _ (h.differentiate c hp _ (Q.skew i i)) (hd i)
  upper i j hij := by
    have he := h.scalar 0 _ (h.differentiate c hp _ (Q.skew i j))
      (fun Z ↦ by rw [hu i j hij,zero_mul])
    rw [zero_smul] at he
    exact he
  lie i j _ := h.bracket c hp _ _ (Q.skew i j) (Q.skew j i)

end Represents

end BMSZ.Theory.SiegelJet
