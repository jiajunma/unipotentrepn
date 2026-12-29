import CombUnipotent.CountingProof.UnitaryMerge

/-! # Kernels of the three unitary block maps in Counting (6.19)

Ordinary type A in even rank has two ordinary inputs. In odd rank the
first group has a determinant sheet, which acts trivially on the ambient
ordinary space. For the covered target exactly the diagonal sign is lost.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}
variable {cv : Bool} {p q : Signs}

theorem merge_base (h : cv = true → b.1 = true ∧ g.1 = true)
    {x : group b × group g} (he : merge cv h x = 1) :
    projection b x.1 = 1 ∧ projection g x.2 = 1 := by
  have hm := congrArg (projection _) he
  rw [merge_matrix, map_one, ← diagonal_one (cv := cv) (b := b) (g := g)] at hm
  exact diagonal_injective hm

theorem ordinary_injective (p q : Signs) :
    Function.Injective (merge (b := (false, p)) (g := (false, q)) false (by simp)) := by
  intro x y e
  have hm := congrArg (projection _) e
  rw [merge_matrix, merge_matrix] at hm
  obtain ⟨h, k⟩ := diagonal_injective hm
  exact Prod.ext (plain_injective rfl h) (plain_injective rfl k)

theorem sign_kernel (x : group (true, p)) :
    projection (true, p) x = 1 ↔ x = 1 ∨ x = signFlip p := by
  simpa using sheet_iff x 1

theorem odd_kernel (x : group (true, p) × group (false, q)) :
    merge false (by simp) x = 1 ↔ x = 1 ∨ x = (signFlip p, 1) := by
  constructor
  · intro h
    obtain ⟨hb, hg⟩ := merge_base _ h
    have hg' : x.2 = 1 := plain_injective rfl (hg.trans (map_one _).symm)
    exact ((sign_kernel _).mp hb).imp (fun he ↦ Prod.ext he hg') (fun he ↦ Prod.ext he hg')
  · rintro (rfl | rfl)
    · exact map_one _
    · apply plain_injective rfl
      rw [merge_matrix, flip_matrix, map_one, diagonal_one, map_one]

theorem covered_kernel (x : group (true, p) × group (true, q)) :
    merge true (by simp) x = 1 ↔ x = 1 ∨ x = (signFlip p, signFlip q) := by
  constructor
  · intro h
    obtain ⟨hb, hg⟩ := merge_base _ h
    have hz := congrArg (scalar _) h
    rw [merge_phase, map_one, ite_eq_left rfl] at hz
    rcases (sign_kernel _).mp hb with he | he <;>
      rcases (sign_kernel _).mp hg with hf | hf
    · exact Or.inl (Prod.ext he hf)
    · rw [he, hf, map_one, flip_phase, one_mul] at hz
      norm_num at hz
    · rw [he, hf, map_one, flip_phase, mul_one] at hz
      norm_num at hz
    · exact Or.inr (Prod.ext he hf)
  · rintro (rfl | rfl)
    · exact map_one _
    · apply group_ext
      · rw [merge_matrix, flip_matrix, flip_matrix, diagonal_one, map_one]
      · simp [merge_phase, flip_phase]

theorem flip_image (p q : Signs) :
    merge true (by simp) (signFlip p, (1 : group (true, q))) = signFlip (p + q) := by
  apply group_ext
  · rw [merge_matrix, flip_matrix, map_one, diagonal_one]
    rfl
  · simp [merge_phase, flip_phase]
    rfl

end BMSZ.Counting.Standard.UnitaryBlocks
