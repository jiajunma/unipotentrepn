import CombUnipotent.CrossAction.CanonicalKLV

/-! # A generating set for the direct product of the two integral Weyl groups -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical


variable {G L I J : Type} [Group G] [Group L]

def productGenerators (e : I → G) (f : J → L) : I ⊕ J → G × L :=
  Sum.elim (fun i ↦ (e i,1)) (fun j ↦ (1,f j))

theorem generate_product {e : I → G} {f : J → L}
    (he : Subgroup.closure (Set.range e) = ⊤)
    (hf : Subgroup.closure (Set.range f) = ⊤) :
    Subgroup.closure (Set.range (productGenerators e f)) = ⊤ := by
  let T := Subgroup.closure (Set.range (productGenerators e f))
  have hG : (⊤ : Subgroup G) ≤ T.comap (MonoidHom.inl G L) := by
    rw [← he,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure ⟨.inl i,rfl⟩
  have hL : (⊤ : Subgroup L) ≤ T.comap (MonoidHom.inr G L) := by
    rw [← hf,Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact Subgroup.subset_closure ⟨.inr j,rfl⟩
  apply top_unique
  rintro ⟨x,y⟩ _
  have hu : (x,1) ∈ T := hG (Subgroup.mem_top x)
  have hv : (1,y) ∈ T := hL (Subgroup.mem_top y)
  simpa using T.mul_mem hu hv

end Canonical

end BMSZ.Counting.CrossAction
