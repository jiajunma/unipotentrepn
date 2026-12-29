import CombUnipotent.Theory.JAMSDetCover

/-! # The two sheets and their common projection onto the full complex linear group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem cover_mem {n : ℕ} (g : (Mat n)ˣ) (z : ℂˣ) :
    (g,z) ∈ detCover n ↔ z ^ 2 = GeneralLinearGroup.det g := by
  change ((MonoidHom.snd (Mat n)ˣ ℂˣ) ^ 2) (g, z) =
      (GeneralLinearGroup.det.comp (MonoidHom.fst (Mat n)ˣ ℂˣ)) (g, z) ↔
    z ^ 2 = GeneralLinearGroup.det g
  rw [MonoidHom.pow_apply]
  rfl

theorem cover_surjective (n : ℕ) :
    Function.Surjective (detProjection n) := by
  intro g
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (GeneralLinearGroup.det g).val (n := 2) (by decide)
  have hz0 : z ≠ 0 := by
    intro h
    have hdet : (GeneralLinearGroup.det g).val = 0 := by
      rw [← hz, h]
      simp
    exact (GeneralLinearGroup.det g).ne_zero hdet
  let u : ℂˣ := Units.mk0 z hz0
  have hu : u ^ 2 = GeneralLinearGroup.det g := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hz
  refine ⟨⟨(g, u), ?_⟩, ?_⟩
  · change ((MonoidHom.snd (Mat n)ˣ ℂˣ) ^ 2) (g, u) = GeneralLinearGroup.det g
    rw [MonoidHom.pow_apply]
    exact hu
  · rfl

theorem cover_coordinate {n : ℕ} (a : detCover n) :
    a.val.2 ^ 2 = GeneralLinearGroup.det (detProjection n a) := by
  have h := a.property
  change ((MonoidHom.snd (Mat n)ˣ ℂˣ) ^ 2) a.val = GeneralLinearGroup.det a.val.1 at h
  rw [MonoidHom.pow_apply] at h
  exact h

theorem cover_fibre_values {z w : ℂˣ} (h : z ^ 2 = w ^ 2) :
    z = w ∨ z = -w := by
  have h' : (z : ℂ) ^ 2 = (w : ℂ) ^ 2 := by
    simpa using congrArg (fun u : ℂˣ => (u : ℂ)) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with hzw | hzw
  · exact Or.inl (Units.ext hzw)
  · right
    apply Units.ext
    simpa using hzw

theorem cover_pair_distinct {n : ℕ} (g : (Mat n)ˣ) (z : ℂˣ) :
    (g,z) ≠ (g,-z) := by
  intro h
  have h' : z.val = -z.val := by
    simpa using congrArg (fun a : (Mat n)ˣ × ℂˣ ↦ a.2.val) h
  have hsum : z.val + z.val = 0 :=
    (congrArg (fun x : ℂ ↦ x + z.val) h').trans (neg_add_cancel _)
  have hmul : (2 : ℂ) * z.val = 0 := by
    rw [two_mul]
    exact hsum
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  exact z.ne_zero ((mul_eq_zero.mp hmul).resolve_left htwo)

theorem cover_other_sheet {n : ℕ} (g : (Mat n)ˣ) (z : ℂˣ) (h : (g,z) ∈ detCover n) :
    (g,-z) ∈ detCover n := by
  change z ^ 2 = GeneralLinearGroup.det g at h
  change (-z) ^ 2 = GeneralLinearGroup.det g
  rw [neg_sq]
  exact h

end BMSZ.Theory.Paper.JAMS.Family
