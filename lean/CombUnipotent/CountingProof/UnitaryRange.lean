import CombUnipotent.CountingProof.UnitaryKernel

/-! # The full preimage of the unitary block subgroup

The image contains both sheets over every allowed pair of matrices
when the target is covered. Equivalently it is cut out by the vanishing
of the two off-diagonal blocks, including in dimension zero.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}
variable {cv : Bool}

theorem lift_matrix {A : Sq g} (ha : Signature.Unitary g A) :
    ∃ x : group g, projection g x = A := by
  have hd : A.det ≠ 0 := left_ne_zero_of_mul_eq_one (Opposition.unitary_det ha)
  let x : group (Opposition.plain g) :=
    ⟨(GeneralLinearGroup.mkOfDetNeZero A hd, 1), ha, rfl⟩
  obtain ⟨y, hy⟩ := Opposition.forget_onto g x
  exact ⟨y, congrArg (projection (Opposition.plain g)) hy⟩

def firstBlock (A : Sq (ambient cv b g)) : Sq b :=
  A.submatrix (axes cv b g ∘ Sum.inl) (axes cv b g ∘ Sum.inl)

def lastBlock (A : Sq (ambient cv b g)) : Sq g :=
  A.submatrix (axes cv b g ∘ Sum.inr) (axes cv b g ∘ Sum.inr)

theorem first_diagonal (A : Sq b) (D : Sq g) : firstBlock (diagonal cv A D) = A := by
  ext i j
  simp [firstBlock, diagonal]

theorem last_diagonal (A : Sq b) (D : Sq g) : lastBlock (diagonal cv A D) = D := by
  ext i j
  simp [lastBlock, diagonal]

theorem diagonal_iff {A : Sq b} {D : Sq g} :
    Signature.Unitary (ambient cv b g) (diagonal cv A D) ↔
      Signature.Unitary b A ∧ Signature.Unitary g D := by
  refine ⟨fun h ↦ ?_, fun h ↦ diagonal_preserves h.1 h.2⟩
  have eq (u v : V b) (w z : V g) :
      Q b (A *ᵥ u) (A *ᵥ v) + Q g (D *ᵥ w) (D *ᵥ z) = Q b u v + Q g w z := by
    obtain ⟨x, hx⟩ := (split cv b g).surjective (u, w)
    obtain ⟨y, hy⟩ := (split cv b g).surjective (v, z)
    have t := h x y
    rw [split_form, diagonal_left, diagonal_left, diagonal_right, diagonal_right, split_form,
      show left x = u from congrArg Prod.fst hx, show right x = w from congrArg Prod.snd hx,
      show left y = v from congrArg Prod.fst hy, show right y = z from congrArg Prod.snd hy] at t
    exact t
  constructor
  · intro u v
    simpa only [mulVec_zero, add_left_inj] using eq u v 0 0
  · intro w z
    simpa only [mulVec_zero, add_right_inj] using eq 0 0 w z

theorem merge_lift (h : cv = true → b.1 = true ∧ g.1 = true)
    (y : group (ambient cv b g)) (x : group b × group g)
    (hm : projection _ y = projection _ (merge cv h x)) : y ∈ (merge cv h).range := by
  cases cv
  · exact ⟨x, (plain_injective rfl hm).symm⟩
  · rcases b with ⟨c, p⟩
    rcases g with ⟨d, q⟩
    obtain ⟨hc, hd⟩ := h rfl
    change c = true at hc
    change d = true at hd
    subst c
    subst d
    rcases (sheet_iff (p := p + q) y _).mp hm with he | he
    · exact ⟨x, he.symm⟩
    · refine ⟨(signFlip p, 1) * x, ?_⟩
      rw [map_mul, flip_image]
      exact he.symm

theorem merge_range (h : cv = true → b.1 = true ∧ g.1 = true)
    (y : group (ambient cv b g)) :
    y ∈ (merge cv h).range ↔
      projection _ y = diagonal cv (firstBlock (projection _ y)) (lastBlock (projection _ y)) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [merge_matrix, first_diagonal, last_diagonal]
  · intro he
    have hq := form_preserved y
    rw [he, diagonal_iff] at hq
    obtain ⟨x, hx⟩ := lift_matrix hq.1
    obtain ⟨z, hz⟩ := lift_matrix hq.2
    refine merge_lift h y (x, z) ?_
    rw [merge_matrix, hx, hz]
    exact he

end BMSZ.Counting.Standard.UnitaryBlocks
