import CombUnipotent.Theory.SiegelCompactReal

/-! # Real linearity of the compact derivative from the ambient chart -/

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

variable (E : SiegelWitt.Basis u Q)

variable (S : ScalarSection u ψ L) (r : R.CoverData) (hc : Continuous ψ)
  (h : Local E S)

def projected (X : Matrix ι ι ℂ) : End ℂ L.X :=
  derivative E r _ (real_projection E.orthonormal X) (skew_projection E.orthonormal X) S hc

include h in
theorem relation (a : R.native.K) (v : L.X) :
    ∃ l : Matrix ι ι ℂ →ₗ[ℝ] ℂ, ∀ X, S.compact (projected E S r hc X v) a = l X := by
  obtain ⟨f,hf,he⟩ := h a v
  let F : Matrix ι ι ℂ →ₗ[ℂ] (ι → ι → ℂ) :=
    (Matrix.ofLinearEquiv ℂ).symm.toLinearMap.comp (LinearMap.mulLeft ℂ (E.Z a))
  let l := fderiv ℝ f (matrix (E.Z a))
  refine ⟨l.toLinearMap.comp ((F.restrictScalars ℝ).comp (projection Q)),fun X ↦ ?_⟩
  let Y := projection Q X
  let p := path E Y (real_projection E.orthonormal X) (skew_projection E.orthonormal X)
  have hp : p 0 = 1 := (axis E r Y (real_projection E.orthonormal X) (skew_projection E.orthonormal X)).zero
  have hm : HasDerivAt (fun t ↦ matrix (E.Z (a * p t))) (matrix (E.Z a * Y)) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ tangent E Y (real_projection E.orthonormal X) (skew_projection E.orthonormal X) a i j
  have hz : matrix (E.Z (a * p 0)) = matrix (E.Z a) := by rw [hp,mul_one]
  have ht : HasFDerivAt f l (matrix (E.Z (a * p 0))) := by
    rw [hz]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hs : HasDerivAt (fun t ↦ S.compact v (a * p t)) (l (matrix (E.Z a * Y))) 0 := by
    apply (ht.comp_hasDerivAt 0 hm).congr_of_eventuallyEq
    rw [← hz] at he
    filter_upwards [hm.continuousAt.eventually he] with t ht
    exact ht _ rfl
  exact (apply E r Y (real_projection E.orthonormal X) (skew_projection E.orthonormal X) S hc a v).unique hs

def linear (h : Local E S) : Matrix ι ι ℂ →ₗ[ℝ] End ℂ L.X where
  toFun := projected E S r hc
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    apply S.inj
    ext1 a
    obtain ⟨l,he⟩ := relation E S r hc h a v
    rw [LinearMap.add_apply,map_add,add_apply,he,he,he,map_add]
  map_smul' t X := by
    apply LinearMap.ext
    intro v
    apply S.inj
    ext1 a
    obtain ⟨l,he⟩ := relation E S r hc h a v
    rw [RingHom.id_apply,LinearMap.smul_apply,show S.compact (t • projected E S r hc X v) = t • S.compact (projected E S r hc X v) from
      (S.compact.restrictScalars ℝ).map_smul _ _,smul_apply,he,he,map_smul]

end BMSZ.Theory.SiegelCompact
