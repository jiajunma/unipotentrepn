import CombUnipotent.Fock.Tensor

/-! # Testing nonzero Hausdorff coinvariants by an invariant functional -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

variable {G H : Type} [Group G] [Group H]
  {X T : Action (G × H)} {P : Action H} {Z : Action G}

/-- The scalar extension property of the completed projective tensor product. -/
def Tensor.Extends (D : Tensor X P T) : Prop :=
  ∀ f : X.V →ₗ[ℂ] P.V →ₗ[ℂ] ℂ, Continuous (fun p : X.V × P.V ↦ f p.1 p.2) →
    ∃ F : T.V →L[ℂ] ℂ, ∀ x y, F (D.pure x y) = f x y

theorem kills_relations (F : T.V →L[ℂ] ℂ) (hi : ∀ h v, F (T.act (1,h) v) = F v) :
    T.relations ≤ LinearMap.ker F.toLinearMap := by
  apply Submodule.topologicalClosure_minimal _ _ F.isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨h,v,rfl⟩
  change F (T.act (1,h) v - v) = 0
  rw [map_sub,hi,sub_self]

theorem Tensor.extend_invariant (D : Tensor X P T) {f : X.V →ₗ[ℂ] P.V →ₗ[ℂ] ℂ}
    (hi : ∀ h x y, f (X.act (1,h) x) (P.act h y) = f x y)
    {F : T.V →L[ℂ] ℂ} (he : ∀ x y, F (D.pure x y) = f x y) (h v) :
    F (T.act (1,h) v) = F v := by
  let A : T.V →L[ℂ] T.V := ⟨T.act (1,h),T.cont (1,h)⟩
  suffices F.comp A = F from DFunLike.congr_fun this v
  apply ContinuousLinearMap.ext_on D.total
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change F (T.act (1,h) (D.pure x y)) = F (D.pure x y)
  rw [← D.action,he,he,hi]

theorem Tensor.nonzero (D : Tensor X P T) (hu : D.Extends) (hq : T.Coinvariants Z)
    {f : X.V →ₗ[ℂ] P.V →ₗ[ℂ] ℂ} (hc : Continuous fun p : X.V × P.V ↦ f p.1 p.2)
    (hi : ∀ h x y, f (X.act (1,h) x) (P.act h y) = f x y)
    {x y} (hne : f x y ≠ 0) : Nontrivial Z.V := by
  obtain ⟨F,he⟩ := hu f hc
  obtain ⟨q,_,_,hk,_⟩ := hq
  refine ⟨q (D.pure x y),0,fun hz ↦ hne ?_⟩
  have hr : D.pure x y ∈ T.relations := hk ▸
    (show D.pure x y ∈ LinearMap.ker q.toLinearMap from hz)
  rw [← he]
  exact kills_relations F (D.extend_invariant hi he) hr

theorem Tensor.some_survives (D : Tensor X P T) {r : T.V →L[ℂ] Z.V}
    (hs : Function.Surjective r) (hn : Nontrivial Z.V) :
    ∃ x y, r (D.pure x y) ≠ 0 := by
  by_contra! hz
  obtain ⟨z,hz'⟩ := exists_ne (0 : Z.V)
  obtain ⟨w,rfl⟩ := hs z
  exact hz' (D.zero hz w)

end BMSZ.UnitaryFock
