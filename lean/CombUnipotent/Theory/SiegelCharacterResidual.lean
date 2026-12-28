import CombUnipotent.Theory.SiegelCharacterTrivial

/-! # The actual lower Rallis quotient and the compact integral have equal kernels -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} (P : F.SiegelFactors)

open Analysis.Symplectic Analysis.Symplectic.Two QuotientDual StarExact
open RootDensity Module Closure
attribute [local instance] model_poly polynormable_quotient first_quotient
  full_smul dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable (Z : F.Residue (Lower xs)) (hk : xs.sum = 2)

def residualLine (Z : F.Residue (Lower xs)) (hk : xs.sum = 2) :
    (∀ r, Z.space r) ≃L[ℂ] ℂ := by
  letI := endpoint hk
  exact (ContinuousLinearEquiv.piUnique ℂ Z.space).trans (Classical.choice (lower_line Z hk _))

include hk in
theorem residual_signs (r : Lower xs) :
    ((Z.H r).sig.p,(Z.H r).sig.q) = r.val := by
  rw [zero_signature hk]
  have h := lower_dim Z hk r
  rw [Signature.dim] at h
  exact Prod.ext (by simp; omega) (by simp; omega)

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  (B : ScalarSection u ψ L)
  (Q : L.X →L[ℂ] (∀ r, Z.space r)) (ho : Function.Surjective Q)
  (he : ∀ g w, Q (L.τ g w) = Z.action g (Q w))

include hk ho he in
theorem residual_kernel (hw : WeakOn L.τ {d | Direction d}) :
    Q.ker = (average B).ker := by
  let e := residualLine Z hk
  let T := e.toContinuousLinearMap.comp Q
  obtain ⟨z,hz⟩ := e.surjective 1
  obtain ⟨x,hx⟩ := ho z
  have hn : T x ≠ 0 := by
    change e (Q x) ≠ 0
    rw [hx,hz]
    exact one_ne_zero
  have ht (a : R.native.K) (w) : T (L.τ (R.native.K.subtype a) w) = T w := by
    change e (Q _) = e (Q _)
    rw [he,lower_action Z hk]
  rw [← kernel B (Chart.compact u hw) T ht hn]
  ext v
  change Q v = 0 ↔ e (Q v) = 0
  rw [← map_zero e,e.injective.eq_iff]

end BMSZ.Theory.SiegelCharacter
