import CombUnipotent.MYD.MarkedSpan

/-! # When does truncation descend after forgetting the marks?

For types B and D every nonzero integral truncation distinguishes two choices
of marks on the same signed diagram. In the other types the first pair has
nonnegative coordinates, so all admissible truncations descend.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical
variable {s : Kind} {E : ILS} {F G : SYD} {z : ℤ × ℤ} {a : Signs}

theorem free_iff (s : Kind) : free s ↔ s = .B ∨ s = .D := by
  cases s <;> simp [free, oddFree, quaternionic]

theorem allowed_free (hf : free s) (z : ℤ × ℤ) : Allowed s z := by
  exact ⟨by simp [RowOK, hf.1, hf.2], .inl hf⟩

theorem Typed.head (h : Typed s E) : Allowed s (mark E) := by
  cases E with
  | nil => exact allowed_zero _
  | cons _ _ => exact h.1

theorem Typed.truncate (h : Typed s E) (hz : Allowed s z) (he : E.contains z) :
    Typed s (E.truncate z) := by
  cases E with
  | nil => trivial
  | cons x X =>
    refine ⟨?_,h.2⟩
    have hx := h.1
    simp only [ILS.contains] at he
    by_cases hf : free s
    · exact allowed_free hf _
    have hn := hz.2.resolve_left hf
    have hp := hx.2.resolve_left hf
    refine ⟨?_, .inr ⟨by dsimp; omega,by dsimp; omega⟩⟩
    have h₁ := hx.1
    have h₂ := hz.1
    unfold RowOK at h₁ h₂ ⊢
    split at h₁ <;> rename_i hc
    · simp only [hc, ite_true, bothEven, absPair] at h₁ h₂ ⊢
      intro hq
      specialize h₁ hq
      specialize h₂ hq
      omega
    · simp only [ite_eq_right hc, absPair] at h₁ h₂ ⊢
      omega

theorem truncate_generator (z : ℤ × ℤ) (E : ILS) :
    linearTruncate z (generator E) =
      if E.contains z then generator (E.truncate z) else 0 := by
  rw [generator, truncate_single]
  by_cases h : E.contains z <;> simp only [h, ↓reduceDIte, ↓reduceIte]
  rfl

theorem truncate_maps (hz : Allowed s z) :
    (markedSpan s).map (linearTruncate z) ≤ markedSpan s := by
  apply maps_span
  intro E hE
  rw [truncate_generator]
  split
  · next he => exact generator_mem (hE.truncate hz he)
  · exact Submodule.zero_mem _

theorem signedCut_congr (he : point F = point G) (a : Signs) : signedCut F a = signedCut G a := by
  rw [signedCut, signedCut, point_head he]
  split
  · simp only [basis, remove, point_head he, point_cons (point_tail he)]
  · rfl

/-- The integral operator (9.29) on signed diagrams. -/
def signedTruncate (a : Signs) : SYD.Cycle →ₗ[ℤ] SYD.Cycle :=
  Finsupp.linearCombination ℤ fun x ↦ signedCut (Classical.choose x.property) a

theorem signedTruncate_basis (a : Signs) (F : SYD) :
    signedTruncate a (basis F) = signedCut F a := by
  rw [signedTruncate, basis, Finsupp.linearCombination_single, one_smul]
  exact signedCut_congr (Subtype.ext (Classical.choose_spec (point F).property)) a

theorem signedTruncate_maps (ha : RowOK s a) :
    (signedSpan s).map (signedTruncate a) ≤ signedSpan s := by
  rw [signedSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_,⟨F,hF,rfl⟩,rfl⟩
  rw [signedTruncate_basis, signedCut]
  split
  · next hx =>
    apply basis_mem
    have hs : SYD.Typed s F := hF
    have hh := hs.head
    refine ⟨?_,hs.tail⟩
    obtain ⟨hx,hy⟩ := hx
    unfold RowOK at hh ha ⊢
    split at hh <;> rename_i hc
    · simp only [hc, ite_true, bothEven, Prod.fst_sub, Prod.snd_sub] at hh ha ⊢
      intro hq
      specialize hh hq
      specialize ha hq
      omega
    · simp only [ite_eq_right hc, Prod.fst_sub, Prod.snd_sub] at hh ha ⊢
      omega
  · exact Submodule.zero_mem _

theorem forget_truncate (a : Signs) (E : ILS) :
    forget (linearTruncate (intPair a) (generator E)) = forgetCut E a := by
  rw [truncate_generator, forgetCut]
  split <;> simp only [forget_generator, map_zero]

theorem int_abs {z : ℤ × ℤ} (h : 0 ≤ z.1 ∧ 0 ≤ z.2) : intPair (absPair z) = z := by
  ext <;> simp only [intPair, absPair] <;> omega

/-- Criterion ensuring that the two truncation tests agree on this generator. -/
theorem truncation_square (hz : Allowed s z) (hf : ¬free s ∨ z = (0,0))
    (h : Typed s E) :
    signedTruncate (absPair z) (forget (generator E)) =
      forget (linearTruncate z (generator E)) := by
  have hn : 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    rcases hf with hf | rfl
    · exact hz.2.resolve_left hf
    · exact ⟨le_rfl,le_rfl⟩
  have hr : forget (linearTruncate z (generator E)) = forgetCut E (absPair z) := by
    simpa only [int_abs hn] using forget_truncate (absPair z) E
  rw [hr, forget_generator, signedTruncate_basis, eq_comm, forgetCut_iff, int_abs hn]
  intro ha
  obtain ⟨h₁,h₂⟩ := ha
  cases E with
  | nil =>
    change z.1.natAbs ≤ 0 at h₁
    change z.2.natAbs ≤ 0 at h₂
    exact Prod.ext (by omega) (by omega)
  | cons x E =>
    simp only [unmark_cons, hd_cons, absPair] at h₁ h₂
    have hh := h.1.2
    simp only [contains]
    rcases hf with hf | rfl
    · have hx := hh.resolve_left hf
      omega
    · omega

theorem truncation_commutes (hz : Allowed s z) (hf : ¬free s ∨ z = (0,0))
    {v : MarkedCycle} (hv : v ∈ markedSpan s) :
    signedTruncate (absPair z) (forget v) = forget (linearTruncate z v) :=
  ext_on_typed (f := (signedTruncate (absPair z)).comp forget)
    (g := forget.comp (linearTruncate z)) (fun _ h ↦ truncation_square hz hf h) hv

/-- On a free first row, opposite marks force any descending cut to vanish
as a parameter. No linearity of the proposed function is needed. -/
theorem truncation_obstruction (hf : free s) (f : SYD.Cycle → SYD.Cycle)
    (h : ∀ X, Typed s X →
      f (forget (generator X)) = forget (linearTruncate z (generator X))) : z = (0,0) := by
  have h₁ := h [z] ⟨allowed_free hf _,trivial⟩
  have h₂ := h [-z] ⟨allowed_free hf _,trivial⟩
  have ha : absPair (-z) = absPair z := by simp [absPair]
  have eq : ILS.unmark [-z] = ILS.unmark [z] := by
    rw [unmark_cons, unmark_cons, ha]
  have hh : ILS.contains [z] z := by simp [contains]; omega
  by_contra hn
  have he : ¬ILS.contains [-z] z := by
    simp only [contains]
    intro h'
    exact hn (Prod.ext (by omega) (by omega))
  rw [forget_generator, truncate_generator, ite_eq_left hh, forget_generator] at h₁
  rw [forget_generator, eq, truncate_generator, ite_eq_right he, map_zero] at h₂
  simpa [basis] using h₁.symm.trans h₂

/-- Exact classification of factorization through (9.27) on a whole typed group. -/
theorem truncation_factors_iff (hz : Allowed s z) :
    (∃ f : SYD.Cycle →ₗ[ℤ] SYD.Cycle, ∀ v ∈ markedSpan s,
      f (forget v) = forget (linearTruncate z v)) ↔ ¬free s ∨ z = (0,0) := by
  constructor
  · rintro ⟨f,h⟩
    exact or_iff_not_imp_left.mpr fun hf ↦
      truncation_obstruction (not_not.mp hf) f (fun _ hX ↦ h _ (generator_mem hX))
  · exact fun hf ↦ ⟨signedTruncate (absPair z), fun _ h ↦ truncation_commutes hz hf h⟩

end BMSZ.Orbit.MYD
