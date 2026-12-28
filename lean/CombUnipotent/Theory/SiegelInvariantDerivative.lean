import CombUnipotent.Theory.SiegelInvariantQuadratic

/-! # Transporting a real compact derivative through right translation -/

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

omit [DecidableEq ι] in
theorem left {M : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} (h : Tangent M X)
    (Y : Matrix ι ι ℂ) : Tangent (fun t ↦ Y * M t) (Y * X) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun r _ ↦ (h r j).const_mul _

include he

theorem transport (a : R.native.K) (X : Matrix ι ι ℂ) (p : ℝ → R.native.K)
    (h : Tangent (fun t ↦ G.Z (a * p t)) (G.Z a * X)) :
    Tangent (fun t ↦ G.Z (a * p t * k)) (G.Z (a*k) * ad (negative E k) X) := by
  rw [he] at h ⊢
  simp only [SiegelTranslate.matrix E _ k]
  have hh := (left h (positive E k)).right (negative E k)ᴴ
  have hu : (negative E k)ᴴ * negative E k = 1 := (E.down k).unitary
  rw [ad_apply]
  simp only [mul_assoc,← mul_assoc (negative E k)ᴴ (negative E k),hu,one_mul]
  simpa only [mul_assoc] using hh

include hs in
theorem derivative (X) (hx : Q.sharp X = Xᴴ) (hy : Q.sharp X = -X) (v) :
    G.D X (L.τ k.val v) = L.τ k.val (G.D (ad (negative E k) X) v) := by
  obtain ⟨p,hp,hz,hd⟩ := G.tangent X hx hy
  apply S.inj
  ext1 a
  rw [SiegelBarrier.shift]
  have ht := hs.derivative (a*k) v (real (E.down k) hx) (skew (E.down k) hy)
    (p := fun t ↦ a * p t * k) (by rw [hp,mul_one]) (transport E G he k a X p (hz a))
  have hu := hd a (L.τ k.val v)
  simp only [SiegelBarrier.shift] at hu
  exact hu.unique ht

include hs in
theorem differential (X) (hx : Q.sharp X = -X) (v) :
    G.D X (L.τ k.val v) = L.τ k.val (G.D (ad (negative E k) X) v) := by
  obtain ⟨Y,Z,hy,hz,e,h⟩ := Q.decompose G.orthonormal X
  simp only [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    derivative E G he hs k Y hy (h hx).1,derivative E G he hs k Z hz (h hx).2]

end BMSZ.Theory.SiegelInvariant
