import CombUnipotent.Howe.Homogeneous

/-!
# Homogeneous functions pulled back along a linear projection

The power of a submodule of scalar functions is spanned by powers of
individual members, by extraction on a scalar pencil. This describes
the homogeneous functions on either summand, including degree zero.
-/

noncomputable section
namespace BMSZ.Howe
open Module

theorem powers_span {X : Type*} (S : Submodule ℂ (X → ℂ)) (d : ℕ) :
    S ^ d = Submodule.span ℂ (Set.range fun q : S ↦ q.val ^ d) := by
  have le (d : ℕ) : S ^ d ≤ Submodule.span ℂ (Set.range fun q : S ↦ q.val ^ d) := by
    induction d with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨0, pow_zero _⟩
    | succ d ih =>
      rw [pow_succ]
      refine Submodule.mul_le.mpr ?_
      intro f hf g hg
      replace hf := ih hf
      induction hf using Submodule.span_induction with
      | mem h hh =>
        obtain ⟨q, rfl⟩ := hh
        rw [← pow_one g]
        refine Fischer.extract_product q.val g fun t ↦ Submodule.subset_span ?_
        exact ⟨⟨_, S.add_mem (S.smul_mem t q.prop) hg⟩, rfl⟩
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  refine le_antisymm (le d) (Submodule.span_le.mpr ?_)
  rintro _ ⟨q, rfl⟩
  exact Submodule.pow_mem_pow _ q.prop d

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def linearForms (p : End ℂ E) : Dual ℂ E →ₗ[ℂ] (E → ℂ) where
  toFun L := fun x ↦ L (p x)
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

def side (p : End ℂ E) (d : ℕ) : Submodule ℂ (E → ℂ) :=
  (LinearMap.range (linearForms p)) ^ d

theorem side_span (p : End ℂ E) (d : ℕ) :
    side p d = Submodule.span ℂ (Set.range fun L : Dual ℂ E ↦ fun x ↦ L (p x) ^ d) := by
  rw [side, powers_span]
  congr 1
  ext f
  constructor
  · rintro ⟨⟨q, L, rfl⟩, rfl⟩
    exact ⟨L, rfl⟩
  rintro ⟨L, rfl⟩
  exact ⟨⟨_, L, rfl⟩, rfl⟩

theorem side_power (p : End ℂ E) (L : Dual ℂ E) (d : ℕ) :
    (fun x ↦ L (p x) ^ d) ∈ side p d := by
  rw [side_span]
  exact Submodule.subset_span ⟨L, rfl⟩

theorem side_finite [FiniteDimensional ℂ E] (p : End ℂ E) (d : ℕ) :
    FiniteDimensional ℂ (side p d) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp
    (inferInstance : Module.Finite ℂ (LinearMap.range (linearForms p)))).pow d)

theorem side_mul (p : End ℂ E) (i j : ℕ) : side p i * side p j = side p (i+j) :=
  (pow_add _ i j).symm

theorem side_one (p : End ℂ E) (L : Dual ℂ E) : (fun x ↦ L (p x)) ∈ side p 1 := by
  simpa only [pow_one] using side_power p L 1

theorem side_id (d : ℕ) : side (1 : End ℂ E) d = homogeneous E d := by
  rw [side_span]
  rfl

variable {p : End ℂ E} {d : ℕ} {f : E → ℂ}

theorem side_le (p : End ℂ E) (d : ℕ) : side p d ≤ homogeneous E d := by
  rw [side_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, rfl⟩
  exact Submodule.subset_span ⟨L.comp p, rfl⟩

theorem side_scale (hf : f ∈ side p d) {x y : E} {c : ℂ} (e : p x = c • p y) :
    f x = c ^ d * f y := by
  rw [side_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨L, rfl⟩ := hg
    dsimp
    rw [e, map_smul, smul_eq_mul, mul_pow]
  | zero => exact (mul_zero _).symm
  | add a b _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha, hb, mul_add]
  | smul t a _ ha => rw [Pi.smul_apply, Pi.smul_apply, ha, mul_smul_comm]

theorem side_ext (hf : f ∈ side p d) {x y : E} (e : p x = p y) : f x = f y := by
  simpa using side_scale hf (c := 1) (x := x) (y := y) (by rw [one_smul, e])

theorem side_comp (hf : f ∈ side p d) (g : End ℂ E)
    (hg : ∀ x, p (g x) = g (p x)) : f ∘ g ∈ side p d := by
  rw [side_span] at hf
  induction hf using Submodule.span_induction with
  | mem a h =>
    obtain ⟨L, rfl⟩ := h
    simpa only [Function.comp_def, hg, LinearMap.comp_apply] using side_power p (L.comp g) d
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul c _ _ h => exact Submodule.smul_mem _ c h

end BMSZ.Howe
