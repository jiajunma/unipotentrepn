import CombUnipotent.MYD

/-!
# Signatures of theta lifts from orthogonal marked Young diagrams

For types B and D, a block of even row length has two equal nonnegative
multiplicities. Hence such a block contributes zero to the differences
of both the full and the first-column signatures. The two augmentation
parameters agree, so only the standard, (−1,−1) split and zero cases of
the D → C and B → M lifts can occur.
-/

namespace ILS

/-- The row condition for a B- or D-type marked Young diagram.
    The row of length `i + 1` is stored at index `i`. The total dimension
    determines whether the diagram has type B or D. -/
def IsOrthogonal (E : ILS) : Prop :=
  ∀ (i : ℕ) (hi : i < E.length), (i + 1) % 2 = 0 → E[i].1 = E[i].2 ∧ 0 ≤ E[i].1

private theorem signRow_diff (i : ℕ) (pq : ℤ × ℤ)
    (h : (i + 1) % 2 = 0 → pq.1 = pq.2) :
    (signRow i pq).1 - (signRow i pq).2 =
      (firstColSignRow i pq).1 - (firstColSignRow i pq).2 := by
  simp only [signRow, firstColSignRow]
  by_cases hi : i % 2 = 0
  · rw [if_pos hi, show ((i : ℤ) + 1) % 2 = 1 by omega]
    ring
  · rw [if_neg hi, h (by omega)]
    ring

/-- On an orthogonal diagram the full and first-column signature differences agree. -/
theorem IsOrthogonal.sign_diff {E : ILS} (h : E.IsOrthogonal) :
    (sign E).1 - (sign E).2 = (firstColSign E).1 - (firstColSign E).2 := by
  unfold sign firstColSign
  refine List.foldl_rel (r := fun x y : ℤ × ℤ ↦ x.1 - x.2 = y.1 - y.2) rfl ?_
  rintro ⟨pq, i⟩ hm a b hab
  obtain ⟨hi, hpq⟩ := List.mem_zipIdx' hm
  have hrow := signRow_diff i pq (by
    rw [hpq]
    exact fun he ↦ (h i hi he).1)
  simp only
  omega

/-- The B/D twist acts only on odd-length rows and preserves orthogonality. -/
theorem IsOrthogonal.twistBD {E : ILS} (h : E.IsOrthogonal) (tp tn : ℤ) :
    (E.twistBD tp tn).IsOrthogonal := by
  intro i hi he
  simp only [ILS.twistBD, List.length_mapIdx] at hi
  simp only [ILS.twistBD, List.getElem_mapIdx, twistBDRow, he, if_true]
  exact h i hi he

/-- Unequal augmentation parameters, in particular (−2,0) and (0,−2), are impossible. -/
theorem IsOrthogonal.augmentation_eq {E : ILS} (h : E.IsOrthogonal) (n : ℤ) :
    n - (sign E).1 - (firstColSign E).2 = n - (sign E).2 - (firstColSign E).1 := by
  have := h.sign_diff
  omega

/-- Below the split case the lift is zero. -/
theorem IsOrthogonal.thetaLiftToCMTerms_nil {E : ILS} (h : E.IsOrthogonal) (n : ℤ)
    (hsmall : n - (sign E).1 - (firstColSign E).2 < -1) :
    thetaLiftToCMTerms E n = [] := by
  simp only [thetaLiftToCMTerms, h.augmentation_eq n, Prod.mk.injEq]
  have := h.augmentation_eq n
  rw [if_neg (by omega), if_neg (by omega)]

/-- Every surviving untwisted term has the target signature, including split terms. -/
theorem thetaLiftToCMTerms_sign (E : ILS) (n : ℤ) (h : E.IsOrthogonal) :
    ∀ F ∈ thetaLiftToCMTerms E n, sign F = (n, n) := by
  have := h.augmentation_eq n
  rcases lt_trichotomy (n - (sign E).1 - (firstColSign E).2) (-1) with hlt | heq | hgt
  · simp [h.thetaLiftToCMTerms_nil n hlt]
  · exact thetaLiftToCMTerms_sign_split E n heq (by omega)
  · exact thetaLiftToCMTerms_sign_std E n (by omega)

/-- The D → C lift has signature (n,n) for every orthogonal input. -/
theorem thetaLift_DC_sign (E : ILS) (n : ℤ) (h : E.IsOrthogonal) :
    ∀ F ∈ thetaLift_DC E n, sign F = (n, n) := by
  intro F hF
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
  rw [charTwistCM_sign]
  exact thetaLiftToCMTerms_sign E n h G hG

/-- The B → M lift has signature (n,n) with the corrected genuine marking. -/
theorem thetaLift_BM_sign (E : ILS) (n : ℤ) (h : E.IsOrthogonal) :
    ∀ F ∈ thetaLift_BM E n, sign F = (n, n) := by
  intro F hF
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
  rw [charTwistCM_sign]
  exact thetaLiftToCMTerms_sign E n h G hG

end ILS

/-- For C and M the AC step has signature (n,n) on orthogonal source diagrams.
    This includes either choice of pre-twist and does not require testing the
    augmentation parameters of each twisted diagram. -/
theorem AC.step_sign_CM_of_isOrthogonal (source : ACResult) (γ : RootType)
    (hγ : γ = .C ∨ γ = .M) (n : ℤ) (ε_τ ε_wp : Fin 2)
    (hsource : ∀ r ∈ source, ILS.IsOrthogonal r.2) :
    ∀ r ∈ AC.step source γ n n ε_τ ε_wp, ILS.sign r.2 = (n, n) := by
  let twisted := if ε_wp = 1 then source.twistBD (-1) (-1) else source
  have htw : ∀ r ∈ twisted, ILS.IsOrthogonal r.2 := by
    intro r hr
    unfold twisted at hr
    split at hr
    · obtain ⟨⟨c, E⟩, hm, rfl⟩ := List.mem_map.mp hr
      exact (hsource _ hm).twistBD _ _
    · exact hsource _ hr
  have hstep : AC.step source γ n n ε_τ ε_wp = twisted.thetaLift γ n n := by
    rcases hγ with rfl | rfl <;> simp [AC.step, twisted]
  rw [hstep]
  apply ACResult.thetaLift_sign
  rintro E ⟨c, hm⟩
  rcases hγ with rfl | rfl
  · exact ILS.thetaLift_DC_sign E n (htw _ hm)
  · exact ILS.thetaLift_BM_sign E n (htw _ hm)
