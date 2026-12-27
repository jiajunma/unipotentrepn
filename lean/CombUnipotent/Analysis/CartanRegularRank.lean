import CombUnipotent.Analysis.CartanRegularDirections

/-!
# Directions of maximal rank in all signatures
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular

open RootDensity ClassicalSpace Module Conjugacy

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

theorem rows_inner {W : Submodule ℂ V} {n : ℕ} (D : Rows C W n) (i j) :
    C.h (D.v i) (D.v j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · simp [h,D.unit]
  · simp [h,D.ortho i j h]

theorem intact (hd : C.d = 1) (n : ℕ)
    (h₁ : C.ε * C.d = 1 → n ≤ min (finrank ℂ (Plus C)) (finrank ℂ (Minus C)))
    (h₂ : C.ε * C.d = -1 → 2*n ≤ min (finrank ℂ (Plus C)) (finrank ℂ (Minus C))) :
    Nonempty (Directions C n) := by
  obtain ⟨P⟩ := rows C (Plus C) (fun _ ↦ plus_J C hd) n
    (fun h ↦ (le_min_iff.mp (h₁ h)).1) (fun h ↦ (le_min_iff.mp (h₂ h)).1)
  obtain ⟨Q⟩ := rows C (Minus C) (fun _ ↦ minus_J C hd) n
    (fun h ↦ (le_min_iff.mp (h₁ h)).2) (fun h ↦ (le_min_iff.mp (h₂ h)).2)
  refine ⟨combine C _ _ P.mem Q.mem (rows_inner C P) (rows_inner C Q) ?_ ?_⟩
  · intro h i
    rw [map_add,P.real h,Q.real h]
  · intro h i j
    exact ⟨P.skew h i j, flip_zero C (h_zero C (plus_J C hd (P.mem j)) (Q.mem i)),
      h_zero C (P.mem i) (minus_J C hd (Q.mem j)),Q.skew h i j⟩

variable [FiniteDimensional ℂ V]

theorem swapped_real (hd : C.d = -1) (h : C.ε*C.d = 1) (n : ℕ)
    (hn : n ≤ finrank ℂ (Plus C)) : Nonempty (Directions C n) := by
  obtain ⟨p,hp,hu⟩ := choose_plus C (ι := Fin n) (by simpa using hn)
  refine ⟨combine C p (fun i ↦ C.J (p i)) hp (fun i ↦ swap_J C hd (hp i)) hu ?_ ?_ ?_⟩
  · intro i j
    rw [hJ,hu]
    split <;> simp
  · intro _ i
    rw [map_add,C.J_sq,h,one_smul,add_comm]
  · intro he
    rw [h] at he
    norm_num at he

theorem swapped_quaternionic (hd : C.d = -1) (h : C.ε*C.d = -1) (n : ℕ)
    (hn : 2*n ≤ finrank ℂ (Plus C)) : Nonempty (Directions C n) := by
  obtain ⟨p,hp,hu⟩ := choose_plus C (ι := Bool × Fin n) (by simpa using hn)
  refine ⟨combine C (fun i ↦ p (true,i)) (fun i ↦ C.J (p (false,i)))
    (fun i ↦ hp _) (fun i ↦ swap_J C hd (hp _)) ?_ ?_ ?_ ?_⟩
  · intro i j
    simp [hu]
  · intro i j
    simp [hJ,hu]
  · intro he
    rw [h] at he
    norm_num at he
  · intro _ i j
    refine ⟨h_zero C (hp _) (swap_J C hd (hp _)),?_,?_,?_⟩
    · simp [hJ,hu]
    · rw [C.J_sq,h,hsmul',hu]
      simp
    · rw [hJ,h_zero C (hp _) (swap_J C hd (hp _)),map_zero]

variable {C} {R : Signature}

/-- A converse to the one-sided multiplicity condition in Fits.
The converse is needed for constructing independent real directions. -/
def RealCopies (R : Signature) (C : ClassicalSpace V) : Prop :=
  R.copies = 1 → C.ε * C.d = 1

theorem directions (hf : R.Fits C) (hc : RealCopies R C) :
    Nonempty (Directions C R.rank) := by
  have he : min (finrank ℂ (Plus C)) (finrank ℂ (Minus C)) = min R.p R.q := by
    change min C.gradingSignature.1 C.gradingSignature.2 = _
    rw [hf.signature]
  have h₁ (h : C.ε * C.d = 1) : R.rank ≤ min (finrank ℂ (Plus C)) (finrank ℂ (Minus C)) := by
    rw [he,R.rank_eq_div]
    exact Nat.div_le_self _ _
  have h₂ (h : C.ε * C.d = -1) :
      2*R.rank ≤ min (finrank ℂ (Plus C)) (finrank ℂ (Minus C)) := by
    rw [he,R.rank_eq_div]
    rcases R.copies_cases with hr|hr
    · rw [hc hr] at h
      norm_num at h
    · rw [hr]; omega
  rcases C.d_cases with hd|hd
  · exact intact C hd _ h₁ h₂
  · rcases R.copies_cases with hr|hr
    · exact swapped_real C hd (hc hr) _ (le_min_iff.mp (h₁ (hc hr))).1
    · exact swapped_quaternionic C hd (hf.quaternionic hr) _
        (le_min_iff.mp (h₂ (hf.quaternionic hr))).1

end BMSZ.Analysis.Polar.Regular
