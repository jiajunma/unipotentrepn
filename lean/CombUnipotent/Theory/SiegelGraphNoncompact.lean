import CombUnipotent.Theory.SiegelGraphCurve

/-! # Computing the noncompact derivative of the actual action -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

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

open SiegelLength

namespace Model
variable {G : Chart S Q n} (B : Model G)

variable {Y : Matrix ι ι ℂ}

theorem skew (a : R.native.K) (Y : Matrix ι ι ℂ) :
    Q.sharp (Q.sharp Y * G.Z a - Q.sharp (G.Z a) * Y) =
      -(Q.sharp Y * G.Z a - Q.sharp (G.Z a) * Y) := by
  rw [map_sub,Q.reverse,Q.reverse,Q.square,Q.square,neg_sub]

theorem real (a : R.native.K) (hy : Q.sharp Y = Yᴴ) :
    Q.sharp (Q.sharp Y * G.Z a - Q.sharp (G.Z a) * Y) =
      (Q.sharp Y * G.Z a - Q.sharp (G.Z a) * Y)ᴴ := by
  rw [skew,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    hy,G.compatible,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,
    neg_sub]

theorem derivative (hn : Normalized S n) (h : Regular G)
    (hy : Q.sharp Y = Yᴴ) (c : B.Curve Y) (v : L.X) (a : R.native.K) :
    HasDerivAt (fun t ↦ S.compact (L.τ (c.p t) v) a) (G.velocity Y v a) 0 := by
  choose k hk he using fun t ↦ B.evaluate hn a (c.p t)
  have hk₀ : G.Z (k 0) = G.Z a := by rw [← hk,c.start,B.upper,B.lower,inv_one,mul_one]
  have hk' : Tangent (G.Z ∘ k)
      (G.Z a * (Q.sharp Y * G.Z a - Q.sharp (G.Z a) * Y)) := by
    rw [show G.Z ∘ k = _ from (funext hk).symm]
    exact B.entrywise c a
  have hd := h.derivative a v (real a hy) (skew a Y) hk₀ hk'
  have hf := SiegelGraph.jacobian (M := fun t ↦ B.move B.bottom a (c.p t))
    (G.compatible a) hy (by rw [c.start,B.lower]) (B.bottom_derivative c a) n
  have ht := hf.fun_mul hd
  rw [c.start,B.lower,Matrix.det_one,norm_one,inv_one,one_pow,Complex.ofReal_one,one_mul,
    h.value a (k 0) hk₀] at ht
  simpa only [he,Chart.velocity] using ht

/-- Real group structure supplying paths with a prescribed tangent,
and weak smoothness along those paths. -/
def RealDirections : Prop := ∀ Y, Q.sharp Y = Yᴴ → Nonempty (B.Curve Y)

theorem derivatives (hn : Normalized S n) (h : Regular G)
    (d : B.RealDirections) : G.Derivatives := by
  intro Y hy v
  obtain ⟨c⟩ := d Y hy
  obtain ⟨w,hw⟩ := c.weak v
  exact ⟨c.p,w,c.start,c.cont,hw,B.derivative hn h hy c v⟩

end Model

end BMSZ.Theory.SiegelGraph
