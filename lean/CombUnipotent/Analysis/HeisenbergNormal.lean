import CombUnipotent.Analysis.HeisenbergRotation
import CombUnipotent.Analysis.VacuumCartan
import CombUnipotent.Analysis.OscillatorWeightsModel

/-!
# Deriving the Schrödinger normal form

The decomposition below concerns automorphisms of the finite-dimensional
Heisenberg group. No equality between integrals is assumed.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped InnerProductSpace

variable {l : ℕ}
open Weights

namespace Implementer

variable {n m c z z' : ℕ} {t : Coord n} {r : Coord m} {K : Type*}

/-- A Cartan decomposition at the level of symplectic matrices. -/
structure Frame (R : K → Implementer l) (T : Implementer l)
    (c z z' : ℕ) (t : Coord n) (r : Coord m) where
  a : Fin (2*c*n+z) → ℝ
  b : Fin (2*c*m+z') → ℝ
  w : Coord l
  sa : Spectrum c z t a
  sb : Spectrum c z' r b
  pair : Symplectic a (fun j ↦ (b j)⁻¹) w
  k : K
  j : K
  split : ∀ h, (R j).sym (T.sym h) = diagonal w ((R k).sym h)

variable {R : K → Implementer l} {T : Implementer l} (F : Frame R T c z z' t r)

theorem Frame.operator :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u, (R F.j).op (T.op u) = ζ • scale F.w ((R F.k).op u) := by
  let U := ((R F.j).op.toContinuousLinearMap.comp T.op.toContinuousLinearMap).comp
    (R F.k).op.symm.toContinuousLinearMap
  have hi (u v : Model l) : pairing (U u) (U v) = pairing u v := by
    change pairing ((R F.j).op (T.op ((R F.k).op.symm u)))
      ((R F.j).op (T.op ((R F.k).op.symm v))) = _
    rw [(R F.j).iso,T.iso,← (R F.k).iso ((R F.k).op.symm u) ((R F.k).op.symm v)]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hc (a : Point l) (u : Model l) :
      U (rho a u) = rho (diagonal F.w a) (U u) := by
    obtain ⟨h,rfl⟩ := (R F.k).sym.surjective a
    obtain ⟨v,rfl⟩ := (R F.k).op.surjective u
    rw [← (R F.k).cov]
    simp only [U,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply,T.cov,(R F.j).cov,F.split]
  obtain ⟨ζ,hζ,h⟩ := diagonal_unique F.w U hi hc
  refine ⟨ζ,hζ,fun u ↦ ?_⟩
  simpa only [U,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h ((R F.k).op u)

theorem Frame.normal :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u v, pairing (T.op u) v =
      ∫ x, schrodinger F.w ζ ((R F.k).op u) ((R F.j).op v) x := by
  obtain ⟨ζ,hζ,h⟩ := F.operator
  exact ⟨ζ,hζ,fun u v ↦ by rw [← (R F.j).iso,h,scale_coefficient]⟩

def realMap (R : K → Implementer l) (k : K) : Model l →ₗ[ℝ] Model l :=
  (R k).op.toLinearEquiv.toLinearMap.restrictScalars ℝ

include F in
theorem Frame.model (u v : Model l) :
    InModel (realMap R) u v c (2*c*n+z : ℕ) (2*c*m+z' : ℕ) t r (pairing (T.op u) v) := by
  obtain ⟨ζ,hζ,h⟩ := F.normal
  refine ⟨F.w,ζ,F.k,F.j,?_,hζ,h u v⟩
  simpa only [Fintype.card_fin] using F.pair.weightSum_dim F.sa F.sb.dual

include F in
theorem Frame.vacuum (hR : ∀ k, (R k).UnitaryFrame) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue c z z' t r ζ
      (pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)) := by
  obtain ⟨α,hα,h⟩ := F.normal
  obtain ⟨β,hβ,hk⟩ := (R F.k).vacuum (hR _)
  obtain ⟨γ,hγ,hj⟩ := (R F.j).vacuum (hR _)
  exact ⟨α*β*star γ,by simp [hα,hβ,hγ],
    F.a,F.b,l,F.w,α,β,γ,⟨F.sa⟩,⟨F.sb⟩,⟨F.pair⟩,rfl,by rw [h,hk,hj]⟩

end Implementer
end BMSZ.Analysis.Heisenberg
