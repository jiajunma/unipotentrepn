import CombUnipotent.Howe.SignedOuter

/-! # Independent signs in all dimensions, including the even orthogonal plane -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

theorem sign_permutation {r : ℕ} (i : Fin r) (σ : Equiv.Perm (Fin r)) (l : Fin r → ℂ) :
    signChange (σ i) l ∘ σ = signChange i (l ∘ σ) := by
  ext j
  simp [signChange,σ.injective.eq_iff]

theorem spectral_sign (hc : classicalSize f n) (i : Fin (n/2)) (l : Fin (n/2) → ℂ)
    (z : Subalgebra.center ℂ (f.U n)) (hz : z.val ∈ f.invariants n) :
    matrixCharacter f n l z = matrixCharacter f n (signChange i l) z := by
  rcases hc with rfl|⟨rfl,hn⟩
  · rcases Nat.even_or_odd n with hn|hn
    · let j : Fin (n/2) := ⟨n/2-1,by have := i.isLt;omega⟩
      let σ := Equiv.swap i j
      have hs : σ j = i := Equiv.swap_apply_right _ _
      have e : signChange i l ∘ σ = signChange j (l ∘ σ) := by
        simpa only [hs] using sign_permutation j σ l
      rw [spectral_permutation (Or.inl rfl) σ l,
        spectral_permutation (Or.inl rfl) σ (signChange i l),e]
      exact even_last_sign hn (by simp only [j];have := i.isLt;omega) _ z hz
    exact DFunLike.congr_fun (odd_spectral_sign hn i l) z
  exact DFunLike.congr_fun (symplectic_spectral_sign hn i l) z

theorem spectral_signs (hc : classicalSize f n)
    (z : Subalgebra.center ℂ (f.U n)) (hz : z.val ∈ f.invariants n)
    (l k : Fin (n/2) → ℂ) (he : ∀ i, l i ^ 2 = k i ^ 2) :
    matrixCharacter f n l z = matrixCharacter f n k z := by
  suffices h : ∀ s : Finset (Fin (n/2)), ∀ u : Fin (n/2) → ℂ,
      (∀ i, u i ^ 2 = k i ^ 2) → (∀ i ∉ s, u i = k i) →
      matrixCharacter f n u z = matrixCharacter f n k z from
    h Finset.univ l he (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u _ hu
    rw [show u = k from funext fun i ↦ hu i (by simp)]
  | @insert i s _ ih =>
    intro u eu hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eu i) with e|e
    · refine ih u eu (fun j hj ↦ ?_)
      by_cases h : j = i
      · exact h.symm ▸ e
      exact hu j (by simp [h,hj])
    refine (spectral_sign hc i u z hz).trans (ih _ ?_ ?_)
    · intro j
      unfold signChange
      split <;> simp [eu]
    intro j hj
    by_cases h : j = i
    · subst j
      simp [signChange,e]
    simp [signChange,h,hu j (by simp [h,hj])]

end BMSZ.Theory.Paper.JAMS.Family
