import CombUnipotent.CountingProof.MetaplecticSum

/-! # The kernel and the image of the lifted sum

The image contains both lifts of each ordinary block element. Even
for two zero-dimensional summands the common sign is the only
nonidentity element of the kernel.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {m n : ℕ}

theorem merge_kernel (x : Mp m × Mp n) :
    mpSum m n x = 1 ↔
      x = 1 ∨ x = (centralSign (symp m), centralSign (symp n)) := by
  constructor
  · rintro h
    have he := congrArg (project (symp (m+n))) h
    rw [merge_projection, map_one, ← map_one (sympSum m n)] at he
    have hp := sympSum_injective m n he
    have h₁ := (projection_kernel x.1).mp (congrArg Prod.fst hp)
    have h₂ := (projection_kernel x.2).mp (congrArg Prod.snd hp)
    obtain ⟨a, b⟩ := x
    change a = 1 ∨ a = _ at h₁
    change b = 1 ∨ b = _ at h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact Or.inl rfl
    · exact (sign_ne _ ((merge_last_sign m n).symm.trans h)).elim
    · exact (sign_ne _ ((merge_first_sign m n).symm.trans h)).elim
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact map_one _
    · exact merge_signs m n

theorem merge_fiber (x y : Mp m × Mp n) :
    mpSum m n x = mpSum m n y ↔
      x = y ∨ x = (centralSign (symp m), centralSign (symp n)) * y :=
  fiber_iff merge_kernel x y

theorem merge_range_iff (m n : ℕ) (x : Mp (m+n)) :
    x ∈ (mpSum m n).range ↔ project (symp (m+n)) x ∈ (sympSum m n).range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (merge_projection y).symm⟩
  · rintro ⟨⟨a, b⟩, h⟩
    obtain ⟨u, rfl⟩ := project_onto (symp m) a
    obtain ⟨v, rfl⟩ := project_onto (symp n) b
    have he : project (symp (m+n)) x = project (symp (m+n)) (mpSum m n (u, v)) :=
      h.symm.trans (merge_projection (u, v)).symm
    rcases (projection_fiber _ _).mp he with hx | hx
    · exact ⟨(u, v), hx.symm⟩
    · refine ⟨(centralSign (symp m), 1) * (u, v), ?_⟩
      rw [map_mul, merge_first_sign, hx]

theorem merge_range_eq (m n : ℕ) :
    (mpSum m n).range = (sympSum m n).range.comap (project (symp (m+n))) :=
  Subgroup.ext (merge_range_iff m n)

end BMSZ.Counting.Metaplectic
