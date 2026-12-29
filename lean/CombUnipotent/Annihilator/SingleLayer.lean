import CombUnipotent.Annihilator.Coordinates

/-! # At most one translated composition factor of a simple pair -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module BMSZ.Theory TypeAPacket
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
    {X Y : HCModule S} {χ : Character D.U} {n : Type} [Fintype n] [DecidableEq n]
    {Δ : D.U →ₐ[ℂ] Matrix n n D.U}

namespace Corner
variable (t : Corner Δ X.M χ) (e : Fibre.Tensor Δ X.M Y.M) (V : Submodule ℂ Y.M.V)

/-- Write the elementary matrix calculation in the coordinates of the tensor. -/
theorem elementary (i j : n) (r : D.U) (v : Y.M.V) :
    ∃ u, Y.M.d t.z.val (e.e.symm (Pi.single i (X.M.d r (e.e (Y.M.d t.z.val v) j)))) =
      Y.M.d u v := by
  obtain ⟨u,hu⟩ := t.lift (Matrix.single i j r)
  refine ⟨u,e.e.injective ?_⟩
  rw [Arrays.on_tensor,e.e.apply_symm_apply,Arrays.on_tensor,Arrays.on_tensor,← hu,
    map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,Arrays.single]

theorem single_mem (hv : ∀ r (v : V), Y.M.d r v ∈ V) (i : n) (x : X.M.V)
    (hx : x ∈ coords X Y t e V) : Y.M.d t.z.val (e.e.symm (Pi.single i x)) ∈ V := by
  let f : X.M.V →ₗ[ℂ] Y.M.V := (Y.M.d t.z.val).comp
    (e.e.symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : n ↦ X.M.V) i))
  change f x ∈ V
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨r,j,v,hv',rfl⟩ := h
    obtain ⟨u,hu⟩ := t.elementary e i j r v
    exact hu.symm ▸ hv u ⟨v,hv'⟩
  | zero => rw [map_zero]; exact V.zero_mem
  | add _ _ _ _ h k => rw [map_add]; exact V.add_mem h k
  | smul r _ _ h => rw [map_smul]; exact V.smul_mem r h

theorem capture (h : X.Simple) (hk : TensorCompact X Y e)
    (hv : ∀ r (v : V), Y.M.d r v ∈ V) (hs : ∀ k (x : V), Y.action k x ∈ V)
    (hn : ∃ v ∈ V, Y.M.d t.z.val v ≠ 0) : ∀ v, Y.M.d t.z.val v ∈ V := by
  intro v
  have he : (∑ i, e.e.symm (Pi.single i (e.e v i))) = v := by
    rw [← map_sum,Finset.univ_sum_single,LinearEquiv.symm_apply_apply]
  rw [← he,map_sum]
  exact V.sum_mem fun i _ ↦ t.single_mem e V hv i _ (by
    rw [t.coords_full e V h hk hs hn]; exact Submodule.mem_top)

variable {I : Type} {Z : I → HCModule S}

theorem leaves {U W : Submodule ℂ Y.M.V} {N : HCModule S} (f : Factor Y.M N.M U W)
    (h : N.Simple) (hc : Generalized χ N.M) :
    ∃ v ∈ W, Y.M.d t.z.val v ∉ U := by
  obtain ⟨x,hx⟩ := @exists_ne _ h.1 (0 : N.M.V)
  obtain ⟨v,rfl⟩ := f.surj x
  refine ⟨_,v.prop,fun hv ↦ hx ?_⟩
  rw [← centre_identity (HCModule.primitive h hc).1 t.one (f.q v),← f.action]
  exact (f.kernel _).mpr hv

include t e in
/-- As soon as a layer over the desired character has been reached,
the whole central image lies below every subsequent layer. -/
theorem one_layer (h : X.Simple) (hk : TensorCompact X Y e) (hs : ∀ i, (Z i).Simple)
    {l : List I} (s : PairSeries Y Z V l) :
    let z := Products.project (fun i ↦ (Z i).M) χ (classOf l)
    z = 0 ∨ ((∃ i, Generalized χ (Z i).M ∧ z = irrBasis I i) ∧
      ∀ v, Y.M.d t.z.val v ∈ V) := by
  dsimp only
  induction s with
  | nil => exact Or.inl (map_zero _)
  | @add U W l i _ le f stable _ ih =>
    have eq : classOf (l ++ [i]) = classOf l + irrBasis I i := by simp [classOf]
    rw [eq,map_add,Products.project_apply]
    by_cases hi : Generalized χ (Z i).M
    · rw [ite_eq_left hi]
      obtain ⟨v,hv,hn⟩ := t.leaves f (hs i) hi
      rcases ih with h₀|⟨_,hw⟩
      · rw [h₀,zero_add]
        exact Or.inr ⟨⟨i,hi,rfl⟩,t.capture e W h hk f.stable stable
          ⟨v,hv,fun he ↦ hn (he.symm ▸ U.zero_mem)⟩⟩
      exact (hn (hw v)).elim
    rw [ite_eq_right hi,add_zero]
    exact ih.imp_right fun ⟨hz,hw⟩ ↦ ⟨hz,fun v ↦ le (hw v)⟩

end Corner
end BMSZ.Counting.Continuation.AV
