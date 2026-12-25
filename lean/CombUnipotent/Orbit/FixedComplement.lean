import CombUnipotent.Orbit.PrescribedKernel

/-! # Fixing the same complement L₀ in (A.7) for all parameters -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap Analysis Hermitian

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {s : Kind} {L F : Submodule ℂ V}

/-- The only auxiliary choice before choosing a sign parameter. -/
structure Slice (C : ClassicalSpace V) (N : Module.End ℂ V) (L : Submodule ℂ V) : Prop where
  stable : Stable C.J L
  compl : IsCompl (range N) L

theorem RealElement.slice (hn : RealElement C N) (hs : RowType C s 0) :
    ∃ L, Slice C N L := by
  have hj : JSquare (quaternionic s) C.J := JSquare.of_classical hs.square
  obtain ⟨L,hJ,hL⟩ := hj.complement (Intertwines.range (show Intertwines C.J C.J N from hn.real))
  exact ⟨L,hJ,hL⟩

variable [FiniteDimensional ℂ V]

theorem Slice.dual (hL : Slice C N L) (hn : RealElement C N) :
    IsCompl (ker N) (C.B.orthogonal L) := by
  rw [← orthogonal_range hn.skew]
  have he := dim_sup hL.compl.disjoint
  rw [hL.compl.sup_eq_top,finrank_top] at he
  apply (Submodule.isCompl_iff_disjoint _ _ (by
    rw [BilinForm.finrank_orthogonal C.nondegenerate,
      BilinForm.finrank_orthogonal C.nondegenerate]
    omega)).mpr
  rw [disjoint_iff,← orthogonal_sup,hL.compl.sup_eq_top]
  exact eq_bot_iff.mpr fun x hx ↦ C.nondegenerate.2 x fun y ↦ hx _ trivial

theorem Slice.retraction (hL : Slice C N L) (hn : RealElement C N) (hs : RowType C s 0) :
    ∃ p : Module.End ℂ V, Intertwines C.J C.J p ∧ (∀ x ∈ ker N, p x = x) ∧
      (∀ x ∈ C.B.orthogonal L, p x = 0) := by
  let p := (ker N).projection _ (hL.dual hn)
  have hf (x) (hx : x ∈ ker N) : p x = x :=
    (Submodule.projection_eq_self_iff (hL.dual hn) x).mpr hx
  have hz (x) (hx : x ∈ C.B.orthogonal L) : p x = 0 :=
    (Submodule.projection_apply_eq_zero_iff (hL.dual hn)).mpr hx
  refine ⟨p,?_,hf,hz⟩
  have hj : JSquare (quaternionic s) C.J := JSquare.of_classical hs.square
  have hK : Stable C.J (ker N) := by simpa using hn.stable_ker 1
  have hp : Stable C.J (C.B.orthogonal L) := by
    intro x hx y hy
    obtain ⟨w,rfl⟩ := C.J_surjective y
    rw [C.B_J,hx w ((hj.mem_iff hL.stable w).mp hy),map_zero]
  intro x
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ ker N ⊔ C.B.orthogonal L by rw [(hL.dual hn).sup_eq_top]; trivial)
  rw [map_add,map_add,map_add,map_add,hf _ ha,hz _ hb,hf _ (hK _ ha),hz _ (hp _ hb),map_zero]

namespace Parabolic.WittData
variable {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ} {H : ClassicalSpace (U × V × W)}
  [FiniteDimensional ℂ U] (Z : WittData C D H)

/-- Choose A with the required kernel on ker X₀ and replace it by A ∘ p.
This forces the adjoint S to take values in the preassigned L₀. -/
theorem choose_map (hs : RowType C s 0) (hn : RealElement C N) (hL : Slice C N L)
    (hf : Stable C.J F) (hl : F ≤ ker N) (hd : finrank ℂ (ker N) ≤ finrank ℂ U + finrank ℂ F) :
    ∃ A : V →ₗ[ℂ] U, Intertwines C.J Z.left A ∧ ker N ⊔ ker A = ⊤ ∧ ker N ⊓ ker A = F ∧
      range (offDiagonal C D A) ≤ L ∧
      (finrank ℂ (ker N) = finrank ℂ U + finrank ℂ F → (ker N).map A = ⊤) := by
  have hj : JSquare (quaternionic s) C.J := JSquare.of_classical hs.square
  have hK : Stable C.J (ker N) := by simpa using hn.stable_ker 1
  obtain ⟨B,hB,_,hi,hm⟩ := hj.prescribed (Z.left_sq hs) hK hf hl hd
  obtain ⟨p,hp,hf',hz⟩ := hL.retraction hn hs
  let A := B.comp p
  have ha (x) (hx : x ∈ ker N) : A x = B x := by rw [show A x = B (p x) from rfl,hf' _ hx]
  have hz' : C.B.orthogonal L ≤ ker A := by
    intro x hx
    rw [mem_ker,show A x = B (p x) from rfl,hz _ hx,map_zero]
  refine ⟨A,hB.comp hp,?_,?_,?_,?_⟩
  · exact top_unique ((hL.dual hn).sup_eq_top ▸ sup_le_sup_left hz' (ker N))
  · rw [← hi]
    ext x
    simp only [Submodule.mem_inf,mem_ker]
    exact and_congr_right fun hx ↦ by rw [ha _ (mem_ker.mpr hx)]
  · rw [← BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C) L]
    rintro _ ⟨w,rfl⟩ v hv
    rw [offDiagonal_spec,mem_ker.mp (hz' hv),map_zero,LinearMap.zero_apply,neg_zero]
  · intro he
    apply top_unique
    intro x _
    obtain ⟨v,hv,rfl⟩ := show x ∈ (ker N).map B by rw [hm he]; trivial
    exact ⟨v,hv,ha v hv⟩

end Parabolic.WittData
end BMSZ.Orbit
