import CombUnipotent.Classical.Cartan

/-!
# Isometries of a classical space

The real group only depends on B and J. Choosing L gives the subgroup preserving
the positive Hermitian form. Its complex counterpart is the centralizer of L
in the complex isometry group.
-/

noncomputable section

namespace BMSZ.ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

/-- Complex-linear isometries of the bilinear form. -/
def isometryGroup : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {a | ∀ x y, C.B (a x) (a y) = C.B x y}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := by
    intro a b ha hb x y
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    change C.B (a.symm x) (a.symm y) = _
    rw [← ha (a.symm x) (a.symm y), a.apply_symm_apply, a.apply_symm_apply]

/-- Centralizer in the linear group, allowing an antilinear operator. -/
def centralizing (f : V → V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {a | ∀ x, f (a x) = a (f x)}
  one_mem' := fun _ ↦ rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (congrArg a (hb x))
  inv_mem' := by
    intro a ha x
    change f (a.symm x) = a.symm (f x)
    apply a.injective
    rw [← ha, a.apply_symm_apply, a.apply_symm_apply]

/-- Real points cut out by J, including the case of quaternionic J. -/
def realGroup := C.isometryGroup ⊓ centralizing C.J

/-- Centralizer of L in the complex isometry group. -/
def complexK := C.isometryGroup ⊓ centralizing C.L

/-- Real points commuting with L. -/
def compactGroup := C.realGroup ⊓ centralizing C.L

theorem compactGroup_eq : C.compactGroup = C.realGroup ⊓ C.complexK := by
  ext a
  exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- Among B-isometries, commuting with J is equivalent to preserving H. -/
theorem mem_realGroup {a : V ≃ₗ[ℂ] V} :
    a ∈ C.realGroup ↔ a ∈ C.isometryGroup ∧ ∀ x y, C.H (a x) (a y) = C.H x y := by
  constructor
  · rintro ⟨ha, hj⟩
    refine ⟨ha, fun x y ↦ ?_⟩
    rw [H, H, hj y, ha]
  · rintro ⟨ha, hh⟩
    refine ⟨ha, fun y ↦ sub_eq_zero.mp (C.nondegenerate.2 _ ?_)⟩
    intro z
    obtain ⟨x, rfl⟩ := a.surjective z
    rw [map_sub, ha]
    exact sub_eq_zero.mpr (mul_left_cancel₀ C.phase_ne_zero (hh x y))

/-- Among real points, commuting with L is equivalent to preserving h. -/
theorem mem_compactGroup {a : V ≃ₗ[ℂ] V} :
    a ∈ C.compactGroup ↔ a ∈ C.realGroup ∧ ∀ x y, C.h (a x) (a y) = C.h x y := by
  constructor
  · rintro ⟨ha, hl⟩
    refine ⟨ha, fun x y ↦ ?_⟩
    rw [h, h, hl x, ha.2 y, ha.1]
  · rintro ⟨ha, hh⟩
    refine ⟨ha, fun x ↦ sub_eq_zero.mp (C.nondegenerate.1 _ ?_)⟩
    intro z
    obtain ⟨v, rfl⟩ := a.surjective z
    obtain ⟨y, rfl⟩ := C.J_surjective v
    rw [map_sub, LinearMap.sub_apply, ha.1, ← ha.2 y]
    exact sub_eq_zero.mpr (hh x y)

theorem mem_complexK {a : V ≃ₗ[ℂ] V} :
    a ∈ C.complexK ↔ a ∈ C.isometryGroup ∧ ∀ x, C.S (a x) = a (C.S x) := by
  constructor
  · rintro ⟨ha, hl⟩
    refine ⟨ha, fun x ↦ ?_⟩
    rw [C.S_apply, C.S_apply, hl x, map_smul]
  · rintro ⟨ha, hs⟩
    refine ⟨ha, fun x ↦ ?_⟩
    rw [C.L_eq_phase_S, C.L_eq_phase_S, hs x, map_smul]

/-- Nilpotent orbits in the complex minus space cannot be replaced by
nilpotent orbits in its real points. -/
theorem eq_zero_of_real_nilpotent {A : Module.End ℂ V} (ha : A ∈ C.p)
    (hr : C.IsReal A) (hn : IsNilpotent A) : A = 0 := by
  obtain ⟨n, hn⟩ := hn
  induction n with
  | zero =>
    simpa using congrArg (fun D ↦ A * D) hn
  | succ n ih =>
    cases n with
    | zero => simpa using hn
    | succ n =>
      apply ih
      ext x
      change (A ^ (n + 1)) x = 0
      by_contra hx
      have hp := C.h_pos hx
      have hAA : A ((A ^ (n + 1)) x) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ', hn, LinearMap.zero_apply]
      have he := C.noncompact_selfAdjoint ha hr ((A ^ n) x) ((A ^ (n + 1)) x)
      rw [hAA, ← Module.End.mul_apply, ← pow_succ'] at he
      rw [he, h, map_zero, map_zero, Complex.zero_re] at hp
      exact lt_irrefl _ hp

end BMSZ.ClassicalSpace
