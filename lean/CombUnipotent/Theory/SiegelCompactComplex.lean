import CombUnipotent.Theory.SiegelCompactLinear

/-! # Complex-linear extension of the compact Lie action -/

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

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

theorem split (c : ℂ) (v : V) : c • v = c.re • v + c.im • (Complex.I • v) := by
  rw [← IsScalarTower.algebraMap_smul ℂ c.re,← IsScalarTower.algebraMap_smul ℂ c.im,
    smul_smul,← add_smul]
  exact congrArg (· • v) (Complex.re_add_im c).symm

def extension (f : V →ₗ[ℝ] W) : V →ₗ[ℂ] W where
  toFun v := f v - Complex.I • f (Complex.I • v)
  map_add' v w := by
    rw [smul_add,map_add,map_add,smul_add,add_sub_add_comm]
  map_smul' c v := by
    rw [RingHom.id_apply,split c v,smul_add,smul_comm Complex.I c.re,
      smul_comm Complex.I c.im,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,
      map_add,map_add,f.map_smul,f.map_smul,f.map_smul,f.map_smul,map_neg,split c]
    simp only [smul_sub,smul_add,smul_comm Complex.I c.im,smul_comm Complex.I c.re,
      smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,smul_neg]
    abel

end

variable (E : SiegelWitt.Basis u Q) (S : ScalarSection u ψ L)
  (r : R.CoverData) (hc : Continuous ψ) (h : Local E S)

def D : Matrix ι ι ℂ →ₗ[ℂ] End ℂ L.X := extension (linear E S r hc h)

theorem line (X : Matrix ι ι ℂ) (hr : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X) :
    D E S r hc h X = derivative E r X hr hs S hc := by
  have he (Y) (hy : Q.sharp Y = Yᴴ) (hy' : Q.sharp Y = -Y)
      (Z : Matrix ι ι ℂ) (hz : projection Q Z = Y) :
      linear E S r hc h Z = derivative E r Y hy hy' S hc := by
    subst Y
    rfl
  have ha := fixed hr hs
  have hz : linear E S r hc h (Complex.I • X) = linear E S r hc h 0 := by
    apply (he 0 (by simp) (by simp) _ ha.2).trans
    exact (he 0 (by simp) (by simp) _ (map_zero _)).symm
  change linear E S r hc h X - Complex.I • linear E S r hc h (Complex.I • X) = _
  rw [hz,map_zero,smul_zero,sub_zero]
  exact he _ hr hs _ ha.1

end BMSZ.Theory.SiegelCompact
