import CombUnipotent.Symmetric.MarkedExchangeBasis
import CombUnipotent.Symmetric.MarkedVelocitySheet
import CombUnipotent.Symmetric.MarkedPlaneUnitary

/-! # An expanding real direction on an exchanged pair of lines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] {x : Marked n}
  {B : Basis (Fin n) ℂ W} {i j : Fin n}

theorem exchange_second (B : Basis (Fin n) ℂ W) (hij : i ≠ j) :
    exchange B i j (B j) = B i := by
  rw [exchange_flip]
  exact exchange_first B hij.symm

theorem exchange_expands (B : Basis (Fin n) ℂ W) (hij : i ≠ j) :
    ∃ v : W, v ≠ 0 ∧ exchange B i j v = ((1 : ℝ) : ℂ) • v := by
  obtain ⟨hn, he⟩ := exchange_eigenvector B hij (exchange B i j)
    (exchange_first B hij) (exchange_second B hij)
  exact ⟨_, hn, by simpa using he⟩

theorem commonCompact_scaled {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* W ≃ₗ[ℂ] W} {φ : G →* ℂ} (hij : i ≠ j) (t : Fin n → ℂˣ)
    (hc : commonCompact ρ φ B (root B i j)) :
    commonCompact ρ φ (B.unitsSMul t) (root (B.unitsSMul t) i j) :=
  commonCompact_of_scale (B.unitsSMul t) hij B (fun k ↦ (t k)⁻¹) (unscale_basis B t) hc

variable {X : LinearData false W}

theorem exchange_real (h : x.LinearFrame X B) (hij : i ≠ j) (hp : x.partner i = j)
    (hi : X.J (B i) = B j) (hj : X.J (B j) = B i) :
    exchange B i j ∈ linearLie X := by
  apply (mem_linearLie X _).mpr
  let A := exchange B i j
  have fi : A (B i) = B j := exchange_first B hij
  have fj : A (B j) = B i := exchange_second B hij
  have fo (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) : A (B k) = 0 :=
    exchange_outside B hi hj
  have he : X.J.comp A = A.comp X.J := by
    apply B.ext
    intro k
    change X.J (A (B k)) = A (X.J (B k))
    by_cases hki : k = i
    · subst k
      rw [fi, hi, fj, hj]
    by_cases hkj : k = j
    · subst k
      rw [fj, hj, fi, hi]
    obtain ⟨ki, kj⟩ := partner_outside x hp hki hkj
    obtain ⟨c, hc⟩ := h k
    rw [fo k hki hkj, map_zero, hc, map_smul, fo (x.partner k) ki kj, smul_zero]
  exact fun v ↦ DFunLike.congr_fun he v

theorem real_noncompact (h : x.LinearFrame X B) (hij : i ≠ j) (hp : x.partner i = j) :
    letI := Frame.matrixTopology B
    ¬ commonCompact X.group.subtype 1 B (root B i j) := by
  let := Frame.matrixTopology B
  intro hc
  obtain ⟨t, hi, hj⟩ := normalize_exchanged h hij hp
  simp [jsign] at hj
  obtain ⟨K, hk, ht⟩ := exchange_mem (B.unitsSMul t) hij X.group.subtype 1
    (commonCompact_scaled hij t hc)
  have hx := exchange_real (linear_frame_scale h t) hij hp hi hj
  obtain ⟨v, hv, he⟩ := exchange_expands (B.unitsSMul t) hij
  exact hv (linear_no_expansion B X K hk hx ht one_ne_zero he)

end BMSZ.Counting.Symmetric.Marked.Cartan
