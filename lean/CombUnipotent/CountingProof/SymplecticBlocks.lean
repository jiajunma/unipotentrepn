import CombUnipotent.CountingProof.SymplecticSum

/-! # The ordinary symplectic block subgroup

The product homomorphism is injective. Its image in the symplectic
group is the inverse image of the closed unitary block subgroup.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {m n : ℕ}

theorem sympSum_val (x : symp m × symp n) :
    (sympSum m n x).val = unitarySum m n (x.1.val, x.2.val) := rfl

theorem sympSum_injective (m n : ℕ) : Function.Injective (sympSum m n) := by
  intro x y he
  have hu := congrArg (fun z : symp (m+n) ↦ projection _ z.val) he
  change projection _ (unitarySum m n (x.1.val, x.2.val)) =
    projection _ (unitarySum m n (y.1.val, y.2.val)) at hu
  change diagonal false (projection _ x.1.val) (projection _ x.2.val) =
    diagonal false (projection _ y.1.val) (projection _ y.2.val) at hu
  obtain ⟨ha, hb⟩ := diagonal_injective hu
  exact Prod.ext (Subtype.ext (plain_injective rfl ha)) (Subtype.ext (plain_injective rfl hb))

theorem sympSum_range (m n : ℕ) (x : symp (m+n)) :
    x ∈ (sympSum m n).range ↔ x.val ∈ (unitarySum m n).range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y.1.val, y.2.val), rfl⟩
  · rintro ⟨⟨a, b⟩, he⟩
    have h : unitarySum m n (a, b) ∈ symp (m+n) := he.symm ▸ x.property
    obtain ⟨ha, hb⟩ := (sum_real a b).mp h
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext he⟩

theorem sympSum_closed (m n : ℕ) :
    IsClosed ((sympSum m n).range : Set (symp (m+n))) := by
  have h : IsClosed ((unitarySum m n).range : Set (group (balanced (m+n)))) :=
    closed_range (b := balanced m) (g := balanced n) (cv := false) (by simp)
  have he : ((sympSum m n).range : Set (symp (m+n))) =
      Subtype.val ⁻¹' ((unitarySum m n).range : Set (group (balanced (m+n)))) :=
    Set.ext (sympSum_range m n)
  rw [he]
  exact h.preimage continuous_subtypeVal

theorem sympSum_cont (m n : ℕ) : Continuous (sympSum m n) := by
  have h : Continuous (unitarySum m n) :=
    merge_cont (b := balanced m) (g := balanced n) (cv := false) (by simp)
  have hv : Continuous fun x : symp m × symp n ↦ (x.1.val, x.2.val) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  exact (h.comp hv).subtype_mk fun x ↦ (sympSum m n x).property

end BMSZ.Counting.Metaplectic
