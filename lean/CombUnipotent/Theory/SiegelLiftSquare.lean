import CombUnipotent.Theory.SiegelLiftDeck

/-! # The exact square of a genuine Siegel character -/

noncomputable section

namespace BMSZ.Theory.SiegelLift
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open BMSZ.Theory.SiegelCharacter Analysis.Symplectic
open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive ClassicalSpace
open Analysis.Polar.Conjugacy

open Analysis.Symplectic.Two Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)

variable {ψ : p.large →* ℂ} (hs : s = .B) (hn : 0 < R.sig.dim) (hψ : p.Natural ψ)

include hs hn hψ

theorem square (t : p.large) : ψ t ^ 2 = sign p t := by
  let χ := ψ * ψ
  have hk (u) (hu : p.siegel.T u = 1) : χ u = 1 := by
    by_cases h : u = 1
    · rw [h,map_one]
    rw [show χ u = ψ u * ψ u from rfl,hψ.genuine hs u ((native_kernel p u).mp hu) h]
    norm_num
  have hq (u) : χ u ^ 4 = 1 := by
    change (ψ u * ψ u) ^ 4 = 1
    rw [mul_pow,fourth p (.inl hs) hψ,one_mul]
  rcases ordinary_cases p.siegel p.paper (involution p (.inl hs)) hk hq with h|h
  · obtain ⟨a,ha,he⟩ := deck p hs hn
    have hm := hψ.genuine hs (a*a) ha he
    rw [map_mul,show ψ a * ψ a = χ a from rfl,h,MonoidHom.one_apply] at hm
    norm_num at hm
  rw [sq]
  exact DFunLike.congr_fun h t

theorem reciprocal_sign : reciprocal ψ = ψ * sign p := by
  apply MonoidHom.ext
  intro t
  have hu : ψ t ≠ 0 := ((Group.isUnit t).map ψ).ne_zero
  rw [reciprocal_apply,MonoidHom.mul_apply]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [mul_right_comm,← sq,square p hs hn hψ]
  exact (sq _).symm.trans (orientation_sq _ _ t)

theorem negative_values {t : p.large} (ht : sign p t = -1) :
    ψ t = Complex.I ∨ ψ t = -Complex.I :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((square p hs hn hψ t).trans (ht.trans Complex.I_sq.symm))

theorem positive_values {t : p.large} (ht : sign p t = 1) :
    ψ t = 1 ∨ ψ t = -1 := by
  rw [← mul_self_eq_one_iff,← sq,square p hs hn hψ,ht]

end BMSZ.Theory.SiegelLift
