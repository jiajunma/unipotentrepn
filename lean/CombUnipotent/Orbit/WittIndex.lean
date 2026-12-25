import CombUnipotent.Orbit.IsotropicStep
import CombUnipotent.Orbit.WittCoordinates

/-! # The exact range of real isotropic dimensions -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Hermitian Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {s : Kind} {k : ℕ}

namespace Isotropic

theorem even (hp : Isotropic C P) (hs : RowType C s 0) (hq : quaternionic s) :
    finrank ℂ P % 2 = 0 :=
  stable_even (hs.square.trans (ite_eq_left hq)) hp.real

/-- Add a real line or a quaternionic line, keeping the original space. -/
theorem increment (hp : Isotropic C P) (hs : RowType C s 0)
    (hl : finrank ℂ P < k) (ha : k ≤ C.gradingSignature.1) (hb : k ≤ C.gradingSignature.2)
    (he : quaternionic s → k%2 = 0) :
    ∃ Q : Submodule ℂ V, P ≤ Q ∧ Isotropic C Q ∧ finrank ℂ P < finrank ℂ Q ∧ finrank ℂ Q ≤ k := by
  let D := hp.adapted.space
  have h₁ : D.gradingSignature.1 + finrank ℂ P = C.gradingSignature.1 :=
    congrArg Prod.fst hp.signature.symm
  have h₂ : D.gradingSignature.2 + finrank ℂ P = C.gradingSignature.2 :=
    congrArg Prod.snd hp.signature.symm
  have hd : RowType D s 0 := hp.adapted.row hs
  cases hq : quaternionic s
  · have hj : JSquare false D.J :=
      JSquare.of_classical (by rw [hd.square,hq]; rfl)
    obtain ⟨T,ht,hr⟩ := real_line hj (by omega) (by omega)
    refine ⟨_,le_sup_left,hp.extend ht,?_⟩
    rw [hp.extend_dim,hr]; omega
  · have hj : D.ε * D.d = -1 := hd.square.trans (ite_eq_left hq)
    have hx := hp.even hs hq
    have hy := he hq
    obtain ⟨T,ht,hr⟩ := quaternionic_line hj (by omega) (by omega)
    refine ⟨_,le_sup_left,hp.extend ht,?_⟩
    rw [hp.extend_dim,hr]; omega

/-- Extend any prescribed flag by a subspace of the requested dimension. -/
theorem extend_to (hp : Isotropic C P) (hs : RowType C s 0)
    (hl : finrank ℂ P ≤ k) (ha : k ≤ C.gradingSignature.1) (hb : k ≤ C.gradingSignature.2)
    (he : quaternionic s → k%2 = 0) :
    ∃ Q : Submodule ℂ V, P ≤ Q ∧ Isotropic C Q ∧ finrank ℂ Q = k := by
  induction hn : k - finrank ℂ P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases h : finrank ℂ P = k
    · exact ⟨P,le_rfl,hp,h⟩
    obtain ⟨R,hpr,hr,h₁,h₂⟩ := hp.increment hs (by omega : finrank ℂ P < k) ha hb he
    obtain ⟨Q,hrq,hq,h₃⟩ := ih (k - finrank ℂ R) (by omega) hr h₂ rfl
    exact ⟨Q,hpr.trans hrq,hq,h₃⟩

theorem exists_iff (hs : RowType C s 0) :
    (∃ P : Submodule ℂ V, Isotropic C P ∧ finrank ℂ P = k) ↔
    k ≤ C.gradingSignature.1 ∧ k ≤ C.gradingSignature.2 ∧ (quaternionic s → k%2 = 0) := by
  constructor
  · rintro ⟨P,hp,rfl⟩
    exact ⟨hp.bounds.1,hp.bounds.2,hp.even hs⟩
  · rintro ⟨ha,hb,he⟩
    obtain ⟨P,_,hp,hd⟩ := (bot C).extend_to hs (by simp) ha hb he
    exact ⟨P,hp,hd⟩

/-- In complex dimensions, O* has maximal rank n rounded down to an
even number. In particular the odd n case has a two-dimensional residual. -/
def limit (s : Kind) (z : Signs) : ℕ :=
  let r := min z.1 z.2
  if quaternionic s then 2*(r/2) else r

theorem greatest (hs : RowType C s 0) :
    IsGreatest {n | ∃ P : Submodule ℂ V, Isotropic C P ∧ finrank ℂ P = n}
      (limit s C.gradingSignature) := by
  constructor
  · apply (exists_iff hs).mpr
    dsimp only [limit]
    split <;> exact ⟨by omega,by omega,by intro; first | contradiction | omega⟩
  · intro n hn
    obtain ⟨ha,hb,he⟩ := (exists_iff hs).mp hn
    dsimp only [limit]
    split
    · next h => have := he h; omega
    · omega

end Isotropic
end BMSZ.Orbit
