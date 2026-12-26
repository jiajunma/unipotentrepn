import CombUnipotent.Orbit.LeviAlign

/-! # Matching Levi blocks over an arbitrary complex isotropic subspace -/

noncomputable section

namespace BMSZ.ClassicalSpace.Null
open Module LinearMap Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {P : Submodule ℂ V} {Q : Submodule ℂ W}

theorem auxiliary (hp : C.Null P) (hq : Isotropic D Q)
    (he : C.ε = D.ε) (hd : finrank ℂ V = finrank ℂ W) (hk : finrank ℂ P = finrank ℂ Q) :
    ∃ E : ClassicalSpace V, E.B = C.B ∧ Isotropic E P := by
  obtain ⟨e,hm⟩ := C.unitary_match D hk
  obtain ⟨f,hf,h⟩ := hp.extend hq.null he hd hm
  have hq' := (D.rebase_preserves f).symm.map hq
  have hi : Q.map f.symm.toLinearMap = P := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((f.symm.finrank_map_eq Q).trans hk.symm)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    have ha : f x = y := (h x).trans (congrArg Subtype.val hx)
    change f.symm y ∈ P
    rw [← ha,f.symm_apply_apply]
    exact x.prop
  exact ⟨D.rebase f,by ext x y; exact hf x y,by rwa [hi] at hq'⟩

/-- Change only the auxiliary real form and Cartan involution. -/
theorem compatible (hp : C.Null P) : ∃ E : ClassicalSpace V, E.B = C.B ∧ Isotropic E P := by
  let k := finrank ℂ P
  have hk : 2*k ≤ finrank ℂ V := hp.dim_le
  rcases C.ε_cases with he|he
  · let D := orthogonal k (finrank ℂ V-k)
    have hs : RowType D .D 0 := RowModel.type .D (k,finrank ℂ V-k)
    have hr : D.gradingSignature = (k,finrank ℂ V-k) := orthogonal_signature _ _
    obtain ⟨Q,hq,h⟩ := (Isotropic.exists_iff (k := k) hs).mpr (by
      rw [hr]; exact ⟨le_rfl,by dsimp; omega,by intro h; contradiction⟩)
    exact hp.auxiliary hq he (by rw [← D.gradingSignature_sum,hr]; dsimp; omega) h.symm
  · have hn := skew_even C.nondegenerate (fun x y ↦ by rw [C.B_swap y x,he,neg_one_mul])
    let n := finrank ℂ V / 2
    let D := symplectic n
    have hs : RowType D .C 0 := RowModel.type .C (n,n)
    have hr : D.gradingSignature = (n,n) := symplectic_signature _
    obtain ⟨Q,hq,h⟩ := (Isotropic.exists_iff (k := k) hs).mpr (by
      rw [hr]; exact ⟨by dsimp [n]; omega,by dsimp [n]; omega,by intro h; contradiction⟩)
    exact hp.auxiliary hq he (by rw [← D.gradingSignature_sum,hr]; dsimp [n]; omega) h.symm

end BMSZ.ClassicalSpace.Null

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C D : ClassicalSpace V} {T S : Module.End ℂ V} {P : Submodule ℂ V} {xs bs : DualPart}

omit [FiniteDimensional ℂ V] in
theorem Flag.change_form (h : Flag C T xs bs P) (hd : D.B = C.B) : Flag D T xs bs P := by
  refine ⟨?_,h.invariant,h.block,?_⟩
  · unfold Null; rw [hd]; exact h.null
  · unfold residualRank; rw [hd]; exact h.residual

theorem Flag.align (h : Flag C T xs bs P) (k : Flag C S xs bs P) (ht : T ∈ C.g) (hu : S ∈ C.g) :
    ∃ f ∈ C.isometryGroup, P.map f.toLinearMap = P ∧ SameBlocks C P (f.conj T) S := by
  obtain ⟨D,hd,hp⟩ := h.null.compatible
  have hx {X} (hx : X ∈ C.g) : X ∈ D.g := by
    intro x y; rw [hd]; exact hx x y
  obtain ⟨f,hf,hg,hk⟩ := hp.align (hx ht) (hx hu) (h.change_form hd) (k.change_form hd)
  refine ⟨f,fun x y ↦ ?_,hg,hk.first,?_⟩
  · rw [← hd]; exact hf x y
  · rw [← hd]; exact hk.second

theorem fixed_maximum (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (hu : S ∈ C.g) (h : Flag C S xs bs P) :
    ∃ U, MaximalAt C U xs bs P ∧ SameBlocks C P U S := by
  obtain ⟨X,hk,hx,hf,_⟩ := over ht hc hs hb h.null h.block.size.symm
  obtain ⟨f,hg,_,he⟩ := hf.align h hx hu
  have hv := skew_transport (f := f) (D := C) hx hg
  exact ⟨_,(maximal_iff ht hc hs hb).mpr
    ⟨hv,hk.conj f,(he.flag hu hv h).unique hv (hk.conj f) hs hb⟩,he⟩

end BMSZ.Orbit.Levi
