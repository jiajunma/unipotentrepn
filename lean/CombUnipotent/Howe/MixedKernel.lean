import CombUnipotent.Howe.KernelCovariance

/-!
# Mixed quadratic kernels and their powers

The mixed component of a compact invariant quadratic is the symbol
of a linear endomorphism on the first phase. Powers of this component
lift that endomorphism on the spanning family of coherent vectors.
-/

noncomputable section
namespace BMSZ.Howe.Split
open Module

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {P : Split E}
  {H : ClassicalSpace E} {G F : Set (End ℂ E)} {i : ℕ}

def MixedLift (P : Split E) (H : ClassicalSpace E) (G : Set (End ℂ E))
    (T : End ℂ (P.Grade i)) : Prop :=
  ∃ A : End ℂ E, Centralizes G A ∧ (∀ x, P.pos (A x) = A x) ∧
    ∀ x, T (P.vector H i x) = P.vector H i (A (P.pos x))

theorem Paired.cross_eq (h : P.Paired H) {q : E → ℂ} {T : End ℂ E}
    (he : ∀ x, q x = H.B x (T x)) (hs : ∀ x y, H.B x (T y) = H.B y (T x)) (z : E) :
    P.cross q z = H.B (P.neg z) ((2 : ℂ) • P.pos (T (P.pos z))) := by
  have hq : q z = H.B (P.pos z + P.neg z) (T (P.pos z + P.neg z)) := by
    rw [P.sum, he]
  have hx (y : E) : H.B (P.neg z) (P.pos y) = H.B (P.neg z) y := by
    have h₁ := congrArg (H.B (P.neg z)) (P.sum y)
    rwa [map_add, h.output, add_zero] at h₁
  change q z - q (P.pos z) - q (P.neg z) = _
  rw [hq, he, he, map_add T, LinearMap.BilinForm.add_left, map_add, map_add,
    hs (P.pos z) (P.neg z), map_smul, hx, two_smul]
  abel

variable [FiniteDimensional ℂ E]

theorem Symmetry.mixed_power (s : P.Symmetry H G) {q : E → ℂ} (hq : q ∈ invariant G 2)
    (i : ℕ) : ∃ T : End ℂ (P.Grade i), P.MixedLift H G T ∧
      s.Intertwines T ∧ P.kernel H i i T = (P.cross q) ^ i := by
  have h : (P.cross q) ^ i ∈ P.fixedGrade G i i := by
    simpa only [one_mul] using P.fixed_pow (P.three_parts s.stable hq).2.1 i
  obtain ⟨U, hu, hU⟩ := s.kernel_preimage h
  obtain ⟨T, ht, he, hs⟩ := quadratic_map H s.preserves hq
  let A := (2 : ℂ) • P.pos.comp T
  have ha (x) : P.pos (A x) = A x := by
    change P.pos ((2 : ℂ) • P.pos (T x)) = _
    rw [map_smul, P.project]
    rfl
  refine ⟨U, ⟨A, ?_, ha, ?_⟩, hu, hU⟩
  · intro g hg x
    change (2 : ℂ) • P.pos (T (g x)) = g ((2 : ℂ) • P.pos (T x))
    rw [ht g hg, s.stable.1 g hg, map_smul]
  intro x
  apply Subtype.ext
  funext y
  rw [← P.kernel_eval H U, hU, Pi.pow_apply, s.paired.cross_eq he hs,
    P.neg_sum, P.pos_sum, P.vector_apply, ha]
  rfl

theorem MixedLift.commute (h : P.Paired H) {T U : End ℂ (P.Grade i)}
    (ht : P.MixedLift H G T) (hu : P.MixedLift H F U)
    (hc : ∀ A B : End ℂ E, Centralizes G A → Centralizes F B →
      (∀ x, P.pos (A x) = A x) → (∀ x, P.pos (B x) = B x) →
      ∀ x, A (B (P.pos x)) = B (A (P.pos x))) : T.comp U = U.comp T := by
  obtain ⟨A, a, ha, ea⟩ := ht
  obtain ⟨B, b, hb, eb⟩ := hu
  apply LinearMap.ext_on_range (vector_span h i)
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, eb, ea, ea, eb, ha, hb, hc A B a b ha hb]

end BMSZ.Howe.Split
