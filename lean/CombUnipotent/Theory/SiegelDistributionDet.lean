import CombUnipotent.Theory.SiegelDistributionHom

/-! # The actual real Jacobian of the position action -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

theorem determinant {n : ℕ} (A : End ℝ (Coord n)) (B : End ℂ (Fin n → ℂ))
    (h : ∀ x, B (extend x) = extend (A x)) :
    ((LinearMap.det A : ℝ) : ℂ) = LinearMap.det B := by
  have he : Complex.ofRealHom.mapMatrix (LinearMap.toMatrix' A) = LinearMap.toMatrix' B := by
    ext i j
    change ((LinearMap.toMatrix' A i j : ℝ) : ℂ) = _
    have hs : Pi.single j (1 : ℂ) = extend (Pi.single j (1 : ℝ)) := by
      funext l
      simp only [Pi.single_apply,extend]
      split <;> simp
    rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,hs,h]
    rfl
  rw [← LinearMap.det_toMatrix' A,← LinearMap.det_toMatrix' B,← he,← RingHom.map_det]
  rfl

open ClassicalSpace SiegelSeed
open Real (exp)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  (P : SiegelSeed.Frame C) (h : C.IsHoweDual D) {n : ℕ}
  (F : Adapted (C.howeSpace D h) n)
open CompactFrame
variable {P h F} {k : K n} (a : Aligned P h F k)

variable {g : C.realGroup} (hg : Keeps P.X g) (u : D.realGroup)

def inverse : End ℂ (P.X →ₗ[ℂ] W) :=
  (post P.X W u.val.symm.toLinearMap).comp (pre P.X W (P.block hg))

theorem inverse_res (r : V →ₗ[ℂ] W) :
    inverse hg u (((pair h g u).val r).comp P.X.subtype) = r.comp P.X.subtype := by
  refine LinearMap.ext fun x ↦ ?_
  change u.val.symm (u.val (r (g.val.symm (g.val x.val)))) = r x.val
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def complexified := (encode a).toLinearMap.comp
  ((inverse hg u).comp (encode a).symm.toLinearMap)

theorem extends_pos (x : Analysis.Coord n) :
    complexified a hg u (extend x) = extend ((position _ (vertical a hg u)).symm x) := by
  obtain ⟨y,rfl⟩ := (position _ (vertical a hg u)).surjective x
  rw [ContinuousLinearEquiv.symm_apply_apply]
  let z := (matrix F k g u).act (y,0)
  have he : (encode a).symm (extend (position _ (vertical a hg u) y)) =
      ((pair h g u).val (decode F k (y,0))).comp P.X.subtype := by
    rw [← matrix_decode]
    apply (encode a).symm_apply_eq.mpr
    exact (encode_decode a z.1 z.2).symm
  change encode a (inverse hg u ((encode a).symm (extend _))) = _
  rw [he,inverse_res,encode_decode]

theorem jacobian [FiniteDimensional ℂ W] :
    (HalfDensity.jac (position _ (vertical a hg u)) : ℂ) =
      LinearMap.det u.val.symm.toLinearMap ^ finrank ℂ P.X *
      LinearMap.det (P.block hg) ^ finrank ℂ W := by
  have he := determinant (position _ (vertical a hg u)).symm.toLinearEquiv.toLinearMap
    (complexified a hg u) (extends_pos a hg u)
  rw [complexified,LinearMap.det_conj,inverse,LinearMap.det_comp,det_post,det_pre] at he
  exact he

end BMSZ.Theory.SiegelDistribution
