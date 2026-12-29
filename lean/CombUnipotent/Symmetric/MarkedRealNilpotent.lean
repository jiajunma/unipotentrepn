import CombUnipotent.Symmetric.MarkedRealNormalizer

/-! # Upper central series and the Cartan condition under complexification -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan.Complexification

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
  {R : LieSubalgebra ℝ L} (A : LieSubalgebra ℝ R)

def joinParts (x y : A) : complexify A :=
  ⟨mix x.val y.val, mix_mem A x.property y.property⟩

theorem join_surjective (z : complexify A) : ∃ x y : A, joinParts A x y = z := by
  obtain ⟨u, v, hu, hv, e⟩ := z.property
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext e⟩

theorem join_lie (x y u v : A) :
    ⁅joinParts A x y, joinParts A u v⁆ =
      joinParts A (⁅x, u⁆ - ⁅y, v⁆) (⁅x, v⁆ + ⁅y, u⁆) :=
  Subtype.ext (mix_lie x.val y.val u.val v.val)

variable (h : IsForm R)
include h

theorem join_zero_iff (x y : A) : joinParts A x y = 0 ↔ x = 0 ∧ y = 0 := by
  have h0 : mix (0 : R) 0 = 0 := mix_real 0
  constructor
  · intro e
    have e' : mix x.val y.val = 0 := congrArg Subtype.val e
    have hp := h.unique (e'.trans h0.symm)
    exact ⟨Subtype.ext hp.1, Subtype.ext hp.2⟩
  · rintro ⟨rfl, rfl⟩
    exact Subtype.ext h0

theorem mem_ucs_iff (k : ℕ) (x y : A) :
    joinParts A x y ∈ (⊥ : LieSubmodule ℂ (complexify A) (complexify A)).ucs k ↔
      x ∈ (⊥ : LieSubmodule ℝ A A).ucs k ∧ y ∈ (⊥ : LieSubmodule ℝ A A).ucs k := by
  induction k generalizing x y with
  | zero =>
    simp only [LieSubmodule.ucs_zero, LieSubmodule.mem_bot, join_zero_iff A h]
  | succ k ih =>
    simp only [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
    let N := (⊥ : LieSubmodule ℝ A A).ucs k
    constructor
    · intro hm
      have test (u : A) : ⁅u, x⁆ ∈ N ∧ ⁅u, y⁆ ∈ N := by
        have hu := hm (joinParts A u 0)
        rwa [join_lie, zero_lie, zero_lie, sub_zero, add_zero, ih] at hu
      exact ⟨fun u ↦ (test u).1, fun u ↦ (test u).2⟩
    · rintro ⟨hx, hy⟩ z
      obtain ⟨u, v, rfl⟩ := join_surjective A z
      rw [join_lie, ih]
      exact ⟨N.sub_mem (hx u) (hy v), N.add_mem (hy u) (hx v)⟩

theorem ucs_top_iff (k : ℕ) :
    (⊥ : LieSubmodule ℝ A A).ucs k = ⊤ ↔
      (⊥ : LieSubmodule ℂ (complexify A) (complexify A)).ucs k = ⊤ := by
  rw [eq_top_iff, eq_top_iff]
  constructor
  · intro ht z _
    obtain ⟨x, y, rfl⟩ := join_surjective A z
    exact (mem_ucs_iff A h k x y).mpr ⟨ht (LieSubmodule.mem_top x), ht (LieSubmodule.mem_top y)⟩
  · intro ht x _
    exact ((mem_ucs_iff A h k x 0).mp (ht (LieSubmodule.mem_top _))).1

theorem nilpotent_iff : LieRing.IsNilpotent A ↔ LieRing.IsNilpotent (complexify A) := by
  rw [LieRing.IsNilpotent, LieRing.IsNilpotent,
    LieModule.isNilpotent_iff_exists_ucs_eq_top ℝ,
    LieModule.isNilpotent_iff_exists_ucs_eq_top ℂ]
  exact exists_congr (ucs_top_iff A h)

theorem cartan_iff : A.IsCartanSubalgebra ↔ (complexify A).IsCartanSubalgebra := by
  constructor
  · intro ha
    exact ⟨(nilpotent_iff A h).mp ha.nilpotent, (normalizer_iff A h).mp ha.self_normalizing⟩
  · intro ha
    exact ⟨(nilpotent_iff A h).mpr ha.nilpotent, (normalizer_iff A h).mpr ha.self_normalizing⟩

end BMSZ.Counting.Symmetric.Marked.Cartan.Complexification
