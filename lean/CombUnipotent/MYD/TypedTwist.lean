import CombUnipotent.MYD.MarkedSpan
import CombUnipotent.MYD.MarkedCount

/-!
# The typed twists of Construction (9.23) and (9.24)

For (9.17) the integer parameters are the two signs, each equal to ±1.
The exponent of the C/M involution is arbitrary. Both operators descend
through (9.27) even on cycles with negative coefficients.
-/

namespace BMSZ.Orbit.MYD

open BMSZ.Analysis (Kind)
open _root_.ILS _root_.ACResult

variable {s : Kind} {E : ILS} {a b : ℤ}

theorem allowed_ordinary (γ : RootType) (z : ℤ × ℤ) :
    Allowed (ordinary γ) z ↔ (γ = .C ∨ γ = .M → z.1 = z.2 ∧ 0 ≤ z.1) := by
  cases γ <;> simp [Allowed, free, ordinary, RowOK, oddFree, quaternionic, SYD.absPair] <;> omega

/-- Definition 9.3 agrees with the validity predicate used by the executable chains. -/
theorem typed_iff_validFor (γ : RootType) (E : ILS) :
    Typed (ordinary γ) E ↔ E.ValidFor γ := by
  induction E generalizing γ with
  | nil => exact iff_of_true trivial (by cases γ <;> intro i hi <;> simp at hi)
  | cons z E ih =>
    rw [Typed, allowed_ordinary, ← ordinary_dual, ih, MarkedCount.valid_cons]

theorem Typed.twistBD (h : Typed s E) (hs : s = .B ∨ s = .D) (a b : ℤ) :
    Typed s (E.twistBD a b) := by
  have ht (γ : RootType) (hg : γ = .Bplus ∨ γ = .D) (he : Typed (ordinary γ) E) :
      Typed (ordinary γ) (E.twistBD a b) := by
    rw [typed_iff_validFor] at he ⊢
    rcases hg with rfl|rfl <;> exact IsOrthogonal.twistBD he _ _
  rcases hs with rfl|rfl
  · exact ht .Bplus (.inl rfl) h
  · exact ht .D (.inr rfl) h

theorem Typed.charTwistCM (h : Typed s E) (hs : s = .C ∨ s = .M) (j : ℤ) :
    Typed s (E.charTwistCM j) := by
  have ht (γ : RootType) (hg : γ = .C ∨ γ = .M) (he : Typed (ordinary γ) E) :
      Typed (ordinary γ) (E.charTwistCM j) := by
    rw [typed_iff_validFor] at he ⊢
    rcases hg with rfl|rfl <;> exact IsSymplectic.charTwistCM he _
  rcases hs with rfl|rfl
  · exact ht .C (.inl rfl) h
  · exact ht .M (.inr rfl) h

theorem twist_generator (E : ILS) (a b : ℤ) :
    linearTwist a b (generator E) = generator (E.twistBD a b) := by
  rw [generator, linearTwist, linear_single (op := fun X ↦ [X.twistBD a b])
    (fun X ↦ by rw [twistBD_pad]; rfl)]
  simp [basisImage, realize, generator]

theorem T_generator (E : ILS) (j : ℤ) :
    linearT j (generator E) = generator (E.charTwistCM j) := by
  rw [generator, linearT, linear_single (op := fun X ↦ [X.charTwistCM j])
    (fun X ↦ by rw [charTwistCM_pad]; rfl)]
  simp [basisImage, realize, generator]

theorem twist_maps (hs : s = .B ∨ s = .D) (a b : ℤ) :
    (markedSpan s).map (linearTwist a b) ≤ markedSpan s := by
  apply maps_span
  intro E h
  rw [twist_generator]
  exact generator_mem (h.twistBD hs _ _)

theorem T_maps (hs : s = .C ∨ s = .M) (j : ℤ) :
    (markedSpan s).map (linearT j) ≤ markedSpan s := by
  apply maps_span
  intro E h
  rw [T_generator]
  exact generator_mem (h.charTwistCM hs _)

private theorem twist_mul_row (i : ℕ) (a b c d : ℤ) (z : ℤ × ℤ) :
    twistBDRow i a b (twistBDRow i c d z) = twistBDRow i (a*c) (b*d) z := by
  by_cases hi : (i+1) % 2 = 0
  · simp only [twistBDRow, hi, ite_true]
  · simp only [twistBDRow, hi, ite_false, mul_pow, Prod.mk.injEq]
    constructor <;> rw [← mul_assoc, mul_mul_mul_comm]

/-- Multiplication of the two signs is composition of the twists. -/
theorem linearTwist_mul (a b c d : ℤ) :
    (linearTwist a b).comp (linearTwist c d) = linearTwist (a*c) (b*d) := by
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply, twist_generator, twist_generator, twist_generator]
  apply congrArg generator
  apply List.ext_getElem
  · simp [ILS.twistBD]
  · intro i hi hj
    simp only [ILS.twistBD, List.getElem_mapIdx]
    exact twist_mul_row _ _ _ _ _ _

theorem linearT_add (j k : ℤ) :
    linearT (j+k) = (linearT k).comp (linearT j) := by
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply, T_generator, T_generator, T_generator, charTwistCM_add]

theorem linearTwist_squared (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (linearTwist a b).comp (linearTwist a b) = LinearMap.id := by
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply, twist_generator, twist_generator, twistBD_involutive E a b ha hb]
  rfl

theorem linearT_squared (j : ℤ) : (linearT j).comp (linearT j) = LinearMap.id := by
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply, T_generator, T_generator, charTwistCM_involutive]
  rfl

/-- Forgetting after (9.23) is identical to forgetting before the twist. -/
theorem forget_twist (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    forget.comp (linearTwist a b) = forget := by
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply, twist_generator, forget_generator, unmark_twist E ha hb,
    forget_generator]

theorem forget_T (j : ℤ) : forget.comp (linearT j) = forget := by
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply, T_generator, forget_generator, unmark_T, forget_generator]

/-- The two units are necessary even when testing only the typed orthogonal span. -/
theorem forget_twist_iff (hs : s = .B ∨ s = .D) (a b : ℤ) :
    (∀ v ∈ markedSpan s, forget (linearTwist a b v) = forget v) ↔
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) := by
  constructor
  · intro h
    have ht : Typed s [(1,1)] := by
      rcases hs with rfl|rfl <;>
        simp [Typed, Allowed, free, RowOK, oddFree, quaternionic]
    have he := h _ (generator_mem ht)
    rw [twist_generator, forget_generator, forget_generator, SYD.basis, SYD.basis,
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)).eq_iff, SYD.point_eq] at he
    have h₀ := he 0
    simp [ILS.twistBD, List.mapIdx_cons, twistBDRow, unmark, SYD.value] at h₀
    omega
  · rintro ⟨ha,hb⟩ v _
    exact DFunLike.congr_fun (forget_twist ha hb) v

private noncomputable def restrictInvolution (V : Submodule ℤ MarkedCycle)
    (f : MarkedCycle →ₗ[ℤ] MarkedCycle) (hf : V.map f ≤ V)
    (hsq : f.comp f = LinearMap.id) : V ≃ₗ[ℤ] V :=
  let g : V →ₗ[ℤ] V := f.restrict (fun x hx ↦ hf ⟨x,hx,rfl⟩)
  have hg : g.comp g = LinearMap.id :=
    LinearMap.ext fun v ↦ Subtype.ext (DFunLike.congr_fun hsq v.val)
  LinearEquiv.ofLinearMap g g hg hg

/-- Equation (9.23) on the integral span of the marked B or D diagrams. -/
noncomputable def twistEquiv (hs : s = .B ∨ s = .D)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    markedSpan s ≃ₗ[ℤ] markedSpan s :=
  restrictInvolution _ _ (twist_maps hs a b) (linearTwist_squared ha hb)

/-- Equation (9.24) and all its powers on the span for C and its cover. -/
noncomputable def TEquiv (hs : s = .C ∨ s = .M) (j : ℤ) :
    markedSpan s ≃ₗ[ℤ] markedSpan s :=
  restrictInvolution _ _ (T_maps hs j) (linearT_squared j)

theorem twistEquiv_apply (hs : s = .B ∨ s = .D)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (v : markedSpan s) :
    (twistEquiv hs ha hb v).val = linearTwist a b v.val := rfl

theorem TEquiv_apply (hs : s = .C ∨ s = .M) (j : ℤ) (v : markedSpan s) :
    (TEquiv hs j v).val = linearT j v.val := rfl

theorem twistEquiv_symm (hs : s = .B ∨ s = .D)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (twistEquiv hs ha hb).symm = twistEquiv hs ha hb := by
  exact LinearEquiv.ext fun _ ↦ rfl

theorem TEquiv_symm (hs : s = .C ∨ s = .M) (j : ℤ) :
    (TEquiv hs j).symm = TEquiv hs j := by
  exact LinearEquiv.ext fun _ ↦ rfl

/-- Uniqueness on the signed span applies equally to both twists. -/
theorem descends_to_identity {f : MarkedCycle →ₗ[ℤ] MarkedCycle}
    (hf : forget.comp f = forget) (g : SYD.Cycle →ₗ[ℤ] SYD.Cycle) (s : Kind) :
    (∀ v ∈ markedSpan s, g (forget v) = forget (f v)) ↔
      ∀ u ∈ signedSpan s, g u = u := by
  rw [← forget_surjective]
  have he (v : MarkedCycle) : forget (f v) = forget v := DFunLike.congr_fun hf v
  constructor
  · rintro h _ ⟨v,hv,rfl⟩
    exact (h v hv).trans (he v)
  · intro h v hv
    exact (h _ ⟨v,hv,rfl⟩).trans (he v).symm

end BMSZ.Orbit.MYD
