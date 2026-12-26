import CombUnipotent.Orbit.LeviAction

/-! # An affine fibre with the two actual Levi endomorphisms fixed -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {xs bs : DualPart}
  {T S : Module.End ℂ V}

/-- For skew matrices preserving P this means their difference acts
trivially on the three graded pieces of the isotropic filtration. -/
structure SameBlocks (C : ClassicalSpace V) (P : Submodule ℂ V)
    (S T : Module.End ℂ V) : Prop where
  first : ∀ x ∈ P, S x = T x
  second : ∀ x ∈ C.B.orthogonal P, S x - T x ∈ P

theorem SameBlocks.third (h : SameBlocks C P S T) (ht : T ∈ C.g) (hu : S ∈ C.g) (x : V) :
    S x - T x ∈ C.B.orthogonal P := by
  intro y hy
  rw [map_sub,sub_eq_zero,eq_neg_of_add_eq_zero_right (hu y x),h.first y hy,
    eq_neg_of_add_eq_zero_right (ht y x)]

theorem SameBlocks.stable (h : SameBlocks C P S T) (hi : ∀ x ∈ P, T x ∈ P) :
    ∀ x ∈ P, S x ∈ P := fun x hx ↦ (h.first x hx).symm ▸ hi x hx

theorem SameBlocks.line (h : SameBlocks C P S T) (z : ℂ) :
    SameBlocks C P (T + z • (S-T)) T := by
  constructor
  · intro x hx
    simp [h.first _ hx]
  · intro x hx
    simpa using P.smul_mem z (h.second x hx)

theorem SameBlocks.quotient (h : SameBlocks C P S T) (ht : T ∈ C.g) (hu : S ∈ C.g)
    (hi : ∀ x ∈ P, T x ∈ P) :
    quotientEnd (h.stable hi) (stable_perp hu (h.stable hi)) =
      quotientEnd hi (stable_perp ht hi) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (P.submoduleOf (C.B.orthogonal P)).mkQ_surjective x
  exact (Submodule.Quotient.eq (P.submoduleOf (C.B.orthogonal P))
    (x := S.restrict (stable_perp hu (h.stable hi)) y) (y := T.restrict (stable_perp ht hi) y)).mpr
    (h.second _ y.prop)

variable [FiniteDimensional ℂ V]

theorem SameBlocks.flag (h : SameBlocks C P S T) (ht : T ∈ C.g) (hu : S ∈ C.g)
    (hf : Flag C T xs bs P) : Flag C S xs bs P := by
  obtain ⟨hp,hi,ha,hb⟩ := (blocks_iff ht).mp hf
  rw [blocks_iff hu]
  refine ⟨hp,h.stable hi,?_,by rwa [h.quotient ht hu]⟩
  have he : S.restrict (h.stable hi) = T.restrict hi := by
    ext x
    exact h.first _ x.prop
  rwa [he]

end BMSZ.Orbit.Levi
