import CombUnipotent.Orbit.LeviAttainment
import CombUnipotent.Orbit.LeviGeometry

/-! # The simultaneous rank maximum for arbitrary complex induction -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs bs : DualPart} {o : Bool} {k : ℕ}
variable {S : Module.End ℂ V} {f : V ≃ₗ[ℂ] V}

omit [FiniteDimensional ℂ V] in
theorem map_perp (hf : f ∈ C.isometryGroup) (P : Submodule ℂ V) :
    C.B.orthogonal (P.map f.toLinearMap) = (C.B.orthogonal P).map f.toLinearMap := by
  ext x
  obtain ⟨x,rfl⟩ := f.surjective x
  constructor
  · intro hx
    refine ⟨x,fun y hy ↦ ?_,rfl⟩
    rw [← hf]
    exact hx _ ⟨y,hy,rfl⟩
  · rintro ⟨z,hz,he⟩ _ ⟨y,hy,rfl⟩
    change f z = f x at he
    change C.B (f y) (f x) = 0
    rw [hf,← f.injective he]
    exact hz y hy

omit [FiniteDimensional ℂ V] in
theorem map_intertwine (hi : ∀ x, S (f x) = f (T x)) (P : Submodule ℂ V) (i : ℕ) :
    (P.map f.toLinearMap).map (S^i) = (P.map (T^i)).map f.toLinearMap := by
  rw [← Submodule.map_comp,← Submodule.map_comp]
  have h : (S^i) ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ (T^i) :=
    LinearMap.ext (HalfFlag.intertwine_pow (f := f.toLinearMap) hi i)
  rw [h]

theorem modDim_equiv (f : V ≃ₗ[ℂ] V) (P Q : Submodule ℂ V) :
    modDim (P.map f.toLinearMap) (Q.map f.toLinearMap) = modDim P Q := by
  have h := modDim_sup (P.map f.toLinearMap) (Q.map f.toLinearMap)
  rw [← Submodule.map_sup,f.finrank_map_eq,f.finrank_map_eq,← modDim_sup] at h
  exact Nat.add_right_cancel h

theorem Flag.transport (h : Flag C T xs bs P) (hf : f ∈ C.isometryGroup)
    (hi : ∀ x, S (f x) = f (T x)) : Flag C S xs bs (P.map f.toLinearMap) := by
  have ha : ∀ y ∈ P.map f.toLinearMap, S y ∈ P.map f.toLinearMap := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.invariant _ hx,(hi x).symm⟩
  refine ⟨?_,ha,fun i ↦ ?_,fun i ↦ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hf x y).trans (h.null _ hx _ hy)
  · rw [← HalfFlag.restrict_rank,map_intertwine hi,f.finrank_map_eq]
    exact h.outer i
  · rw [residualRank,map_perp hf,map_intertwine hi,modDim_equiv]
    exact h.residual i

theorem cm_over (hp : Partition o xs) (hb : bs.SortedGE)
    (he : C.ε = if o then 1 else -1) (hn : C.Null P)
    (hk : finrank ℂ P = bs.sum) (hd : xs.sum + 2*bs.sum = finrank ℂ V) :
    ∃ T, HasColumns T (glInduce o xs bs) ∧ MaximalAt C T xs bs P := by
  have hm := glInduce_spec hp bs
  obtain ⟨T,ht,hc⟩ := hm.valid.matrix he (by rw [hm.size,glRaw_sum,hd])
  obtain ⟨Q,h⟩ := cm_flag hp hb ht hc
  obtain ⟨f,hf,ha⟩ := h.null.conjugate hn (h.block.size.symm.trans hk.symm)
  have hi (x) : (f.conj T) (f x) = f (T x) := by
    change f (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]
  refine ⟨_,hc.conj f,skew_transport (D := C) (f := f) ht hf,?_,fun U hu hu' i ↦
    (hu'.collapse_bound hu he hp hb i).trans_eq ((hc.conj f) i).symm⟩
  rw [← ha]
  exact h.transport hf hi

theorem cm_maximal_iff (hp : Partition o xs) (hb : bs.SortedGE)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ locus C P xs bs) :
    MaximalAt C T xs bs P ↔ HasColumns T (glInduce o xs bs) := by
  obtain ⟨U,hc,hm⟩ := cm_over hp hb he ht.2.null ht.2.block.size.symm
    ((glRaw_sum _ _).symm.trans ht.2.size)
  exact ⟨fun h i ↦ le_antisymm (ht.2.collapse_bound ht.1 he hp hb i)
    ((hc i).symm.trans_le (h.2.2 U hm.1 hm.2.1 i)),
    fun h ↦ ⟨ht.1,ht.2,fun _ hu k i ↦ (k.collapse_bound hu he hp hb i).trans_eq (h i).symm⟩⟩

end BMSZ.Orbit.Levi
