import CombUnipotent.Cartans.RealParameterComposition

/-! # Transfer to the infinitesimal character in (4.10) -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

variable {R : Type} [Ring R] [Algebra ℂ R] {J I E : Type}

/-- A central operator separates an excluded simple factor from the target block. -/
def Separated (X Y : Fibre R) : Prop :=
  ∃ z : R, ∃ a b : ℂ, a ≠ b ∧ (∀ v, X.d z v = a • v) ∧ (∀ v, Y.d z v = b • v)

theorem Separated.exclude {X Y : Fibre R} (h : Separated X Y) (s : Y.Simple) :
    ¬ X.ann ≤ Y.ann := by
  obtain ⟨z,a,b,hab,hx,hy⟩ := h
  refine exclude_other Y s (z := z) ?_ hy hab
  refine mem.mpr fun v ↦ ?_
  rw [map_sub,map_smul,map_one,LinearMap.sub_apply,LinearMap.smul_apply,hx]
  exact sub_self _

/-- Projection retains the order and the multiplicity of all on-block factors. -/
def project (L : List (I ⊕ E)) : List I := L.filterMap (Sum.elim some (fun _ ↦ none))

theorem mem_project {L : List (I ⊕ E)} {i : I} : i ∈ project L ↔ Sum.inl i ∈ L := by
  rw [project,List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,h⟩
    cases j with
    | inl j => exact (Option.some.inj h) ▸ hj
    | inr => cases h
  · exact fun h ↦ ⟨Sum.inl i,h,rfl⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Δ : R →ₐ[ℂ] Matrix ι ι R}
  {X Y S T : Fibre R} {A : J → Fibre R} {B : I → Fibre R}
  {D : E → Fibre R} {F : Type} {C : F → Fibre R}
  {L : List (J ⊕ F)} {K : List (I ⊕ E)}

theorem tensor_transfer (h : Fibre.Tensor Δ X S) (k : Fibre.Tensor Δ Y T)
    (he : X.ann = Y.ann) (l : Series S (Sum.elim A C) ⊤ L) (m : Series T (Sum.elim B D) ⊤ K)
    {j : J} (hj : j ∈ project L) {i : I} (hi : (A j).ann = (B i).ann)
    (s : (B i).Simple) (hoff : ∀ e, Separated (D e) (B i)) :
    ∃ i' ∈ project K, (B i').ann ≤ (B i).ann := by
  have u : S.ann ≤ (A j).ann := l.lower _ (mem_project.mp hj)
  rw [h.same k he,hi] at u
  obtain ⟨i' | e,hw,hle⟩ := m.upper s u
  · exact ⟨i',mem_project.mpr hw,hle⟩
  · exact ((hoff e).exclude s hle).elim

end BMSZ.Counting.Continuation.Wall
