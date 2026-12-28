import CombUnipotent.Theory.SiegelJetMask

/-! # From derivatives on ambient matrices to actual compact sections -/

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

def Represents (G : Chart S Q n) (χ : R.native.K →* ℂ)
    (v : L.X) (P : Mat m → ℂ) : Prop :=
  ∀ a, S.compact v a = SiegelComponent.mask χ a * P (G.Z a)

namespace Represents
variable (c : Component G χ) (h : Represents G χ v P) (hp : ContDiff ℂ ∞ P)
include h

theorem scalar (z : ℂ) (X : Mat m) (h' : Represents G χ (G.D X v) (right X P))
    (hs : ∀ Z, right X P Z = z * P Z) : G.D X v = z • v := by
  apply S.inj
  ext1 a
  rw [map_smul,smul_apply,h',hs,h,smul_eq_mul,mul_left_comm]

include c hp

theorem compact (X : Mat m) (hr : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X) :
    Represents G χ (G.D X v) (right X P) := by
  obtain ⟨p,he,hz,hd⟩ := G.tangent X hr hs
  intro a
  have ht : Tangent (fun t ↦ G.Z (a * p t)) (G.Z a * X) := hz a
  have hm := c.derivative (p := fun t ↦ a * p t) ht
  have hf := (((hp.differentiable (by simp) _).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt
    0 (matrix ht)
  have hu := hm.fun_mul hf
  have hv := hd a v
  unfold Represents at h
  simp only [h] at hv
  simp only [Function.comp_apply,he,mul_one,zero_mul,zero_add] at hu
  exact hv.unique hu

theorem differentiate (X : Mat m) (hs : Q.sharp X = -X) :
    Represents G χ (G.D X v) (right X P) := by
  obtain ⟨Y,W,hy,hw,he,hq⟩ := Q.decompose G.orthonormal X
  intro a
  have hu := h.compact c hp Y hy (hq hs).1 a
  have hv := h.compact c hp W hw (hq hs).2 a
  rw [he,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    add_apply,smul_apply,hu,hv,smul_eq_mul]
  simp only [right,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  ring

end Represents

end BMSZ.Theory.SiegelJet
