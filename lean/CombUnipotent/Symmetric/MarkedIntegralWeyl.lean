import CombUnipotent.Symmetric.MarkedParityWeight

/-! # The two subgroups in Counting (6.22) for type A -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Equiv BMSZ.Counting.Continuation.AV
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ)

theorem parity_le_integral : parityGroup w ≤
    ((roots B a).integralGroup (halfWeight B a w)).comap (weylEquiv B a).toMonoidHom := by
  apply parity_le
  intro k l h e
  change weylEquiv B a (swap k l) ∈ (roots B a).integralGroup (halfWeight B a w)
  rw [weylEquiv_swap B a k l h]
  exact Subgroup.subset_closure ⟨_, (integral_at B a w k l h).mpr e, rfl⟩

theorem integralGroup_iff (g : S n) :
    weylEquiv B a g ∈ (roots B a).integralGroup (halfWeight B a w) ↔ g ∈ parityGroup w :=
  ⟨fun h ↦ (stabilizer_iff B a w g).mp ((lattice B a).integral_le _ h),
    fun h ↦ parity_le_integral B a w h⟩

theorem integral_eq_stabilizer :
    (roots B a).integralGroup (halfWeight B a w) = (lattice B a).stabilizer (halfWeight B a w) := by
  apply SetLike.ext
  intro g
  obtain ⟨g, rfl⟩ := (weylEquiv B a).surjective g
  rw [integralGroup_iff, stabilizer_iff]

theorem parity_image : (parityGroup w).map (weylEquiv B a).toMonoidHom =
    (roots B a).integralGroup (halfWeight B a w) := by
  apply SetLike.ext
  intro g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (integralGroup_iff B a w h).mpr hh
  · obtain ⟨h, rfl⟩ := (weylEquiv B a).surjective g
    exact fun he ↦ ⟨h, (integralGroup_iff B a w h).mp he, rfl⟩

def integralEquiv : parityGroup w ≃* (roots B a).integralGroup (halfWeight B a w) :=
  ((weylEquiv B a).subgroupMap (parityGroup w)).trans (MulEquiv.subgroupCongr (parity_image B a w))

theorem integralEquiv_val (g : parityGroup w) :
    (integralEquiv B a w g).val = weylEquiv B a g.val := rfl

def blockEquiv : (Perm {i // evenLetter w i} × Perm {i // ¬evenLetter w i}) ≃*
    (roots B a).integralGroup (halfWeight B a w) :=
  (parityEquiv w).trans (integralEquiv B a w)

theorem blockEquiv_val (g : Perm {i // evenLetter w i}) (h : Perm {i // ¬evenLetter w i}) :
    (blockEquiv B a w (g, h)).val = weylEquiv B a (Perm.subtypeCongr g h) := rfl

variable {w} {p : ℕ}

theorem integral_top (hw : Roots.Coset p w) :
    (roots B a).integralGroup (halfWeight B a w) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨g, rfl⟩ := (weylEquiv B a).surjective g
  rw [integralGroup_iff, parity_top w hw]
  exact Subgroup.mem_top _

theorem stabilizer_top (hw : Roots.Coset p w) :
    (lattice B a).stabilizer (halfWeight B a w) = ⊤ := by
  rw [← integral_eq_stabilizer, integral_top B a hw]

end BMSZ.Counting.Symmetric.Marked.Cartan
