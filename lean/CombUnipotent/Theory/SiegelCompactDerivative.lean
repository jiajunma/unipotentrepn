import CombUnipotent.Theory.SiegelCompactCurve

/-! # Differentiation in every real compact direction -/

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

open NormedSpace
open scoped Matrix.Norms.Operator

variable (E : SiegelWitt.Basis u Q) (r : R.CoverData)
  (X : Matrix ι ι ℂ) (hr : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X)

theorem tangent (a : R.native.K) :
    Tangent (fun t ↦ E.Z (a * path E X hr hs t)) (E.Z a * X) := by
  have hd : HasDerivAt (fun t : ℝ ↦ exp (t • X)) X 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using! hasDerivAt_exp_smul_const X (0:ℝ)
  intro k j
  simp only [action]
  let f : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    (LinearMap.proj j).comp ((LinearMap.proj k).comp
      ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap.comp (LinearMap.mulLeft ℂ (E.Z a))))
  exact (LinearMap.toContinuousLinearMap (f.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd

variable (S : ScalarSection u ψ L) (hc : Continuous ψ)
include r hc

theorem differentiated (v : L.X) : ∃ w : L.X,
    ∀ a, HasDerivAt (fun t ↦ S.compact v (a * path E X hr hs t)) (S.compact w a) 0 := by
  obtain ⟨p⟩ := native_multiplication u
  obtain ⟨w,hw⟩ := induced_first S p hc _ (direction E r X hr hs) v
  refine ⟨w,fun a ↦ ?_⟩
  have hd := hw ((ContinuousMap.evalCLM ℂ a).comp S.compact)
  change HasDerivAt (fun t ↦ S.compact (L.τ (path E X hr hs t).val v) a) (S.compact w a) 0 at hd
  simpa only [SiegelBarrier.shift] using hd

def vector (v : L.X) := (differentiated E r X hr hs S hc v).choose

theorem vector_spec (v : L.X) (a) : HasDerivAt (fun t ↦ S.compact v (a * path E X hr hs t))
    (S.compact (vector E r X hr hs S hc v) a) 0 :=
  (differentiated E r X hr hs S hc v).choose_spec a

def derivative : End ℂ L.X where

  toFun := vector E r X hr hs S hc
  map_add' v w := by
    apply S.inj
    ext1 a
    rw [map_add,add_apply]
    have hv := vector_spec E r X hr hs S hc v a
    have hw := vector_spec E r X hr hs S hc w a
    have hu := vector_spec E r X hr hs S hc (v+w) a
    rw [map_add] at hu
    exact hu.unique (hv.add hw)
  map_smul' c v := by
    apply S.inj
    ext1 a
    rw [RingHom.id_apply,map_smul,smul_apply,smul_eq_mul]
    have hv := vector_spec E r X hr hs S hc v a
    have hu := vector_spec E r X hr hs S hc (c • v) a
    rw [map_smul] at hu
    exact hu.unique (hv.const_mul c)

theorem apply (a) (v) : HasDerivAt (fun t ↦ S.compact v (a * path E X hr hs t))
    (S.compact (derivative E r X hr hs S hc v) a) 0 :=
  vector_spec E r X hr hs S hc v a

end BMSZ.Theory.SiegelCompact
