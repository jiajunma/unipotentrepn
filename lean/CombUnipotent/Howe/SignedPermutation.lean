import CombUnipotent.Howe.SignedCoroot

/-! # Coordinate swaps from the roots supported in the first half -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

theorem probe_ext (hc : classicalSize f n) {μ ν : Dual ℂ (matrixDiagonal f n)}
    (h : ∀ i : Fin (n/2), μ (probe f (first i)) = ν (probe f (first i))) :
    μ = ν := by
  exact (spectral_all hc μ).symm.trans ((congrArg (spectral f n) (funext h)).trans
    (spectral_all hc ν))

theorem swap_slot {i j : Fin (n/2)} (h : i < j) :
    (first i,first j) ∈ classicalSlots f n := by
  rw [mem_classicalSlots]
  refine ⟨h,Or.inl ?_⟩
  simp only [first,Fin.lt_def,Fin.val_rev]
  omega

theorem difference_coroot (hc : classicalSize f n) {i j : Fin (n/2)} (h : i < j)
    (l : Fin (n/2) → ℂ) :
    spectral f n l ((matrixRoots f n).coroot (entryWeight f (first i) (first j))) =
      l i - l j := by
  let α := entryWeight f (first i) (first j)
  have ha : α ∈ (matrixRoots f n).positive := positive_of_slot hc (swap_slot h)
  obtain ⟨c,hc'⟩ := coroot_entries hc ha
  let H : matrixDiagonal f n := (matrixRoots f n).coroot α
  have e (a : Fin (n/2)) : H.val.val (first a) (first a) =
      c * ((if i = a then 1 else 0) - (if j = a then 1 else 0)) := by
    refine (hc' (first a)).trans ?_
    simp [α,entryWeight,leading_probe]
  have hp : H.val.val (first i) (first i) - H.val.val (first j) (first j) = 2 :=
    (matrixRoots f n).pair _ ha
  rw [e,e,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right h.ne,ite_eq_right h.ne'] at hp
  have eq : c = 1 := by linear_combination (1/2 : ℂ) * hp
  rw [spectral_apply l H]
  change ∑ a : Fin (n/2), l a * H.val.val (first a) (first a) = _
  simp [e,eq,mul_sub,Finset.sum_sub_distrib]

abbrev matrixCharacter (f : Family) (n : ℕ) (l : Fin (n/2) → ℂ) :=
  (matrixRoots f n).canonical.χ (spectral f n l)

theorem swap_lt (hc : classicalSize f n) {i j : Fin (n/2)} (h : i < j)
    (l : Fin (n/2) → ℂ) : matrixCharacter f n l = matrixCharacter f n (l ∘ Equiv.swap i j) := by
  refine (slot_reflect hc (swap_slot h) (spectral f n l)).trans ?_
  apply congrArg (matrixRoots f n).canonical.χ
  apply probe_ext hc
  intro a
  rw [LinearMap.sub_apply,LinearMap.smul_apply,difference_coroot hc h,
    smul_eq_mul,spectral_probe,spectral_probe,Function.comp_apply]
  by_cases hi : i = a
  · subst a
    simp [entryWeight,leading_probe,h.ne']
  by_cases hj : j = a
  · subst a
    simp [entryWeight,leading_probe,h.ne]
  simp [entryWeight,leading_probe,hi,hj,Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]

theorem spectral_swap (hc : classicalSize f n) (i j : Fin (n/2)) (l : Fin (n/2) → ℂ) :
    matrixCharacter f n l = matrixCharacter f n (l ∘ Equiv.swap i j) := by
  rcases lt_trichotomy i j with h|h|h
  · exact swap_lt hc h l
  · rw [h,Equiv.swap_self]; rfl
  rw [Equiv.swap_comm]
  exact swap_lt hc h l

theorem spectral_permutation (hc : classicalSize f n) (σ : Equiv.Perm (Fin (n/2)))
    (l : Fin (n/2) → ℂ) : matrixCharacter f n l = matrixCharacter f n (l ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing l with
  | one => rfl
  | swap_mul σ i j _ ih => exact (spectral_swap hc i j l).trans (ih (l ∘ Equiv.swap i j))

end BMSZ.Theory.Paper.JAMS.Family
