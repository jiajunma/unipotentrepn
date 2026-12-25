import CombUnipotent.Orbit.StableSpaces

/-! # Constructing the off-diagonal maps in (A.4) from a Witt decomposition -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap Hermitian ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The data of (A.2), before choosing S,T or a nilpotent element. -/
structure WittData (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) where
  left : U →ₗ⋆[ℂ] U
  right : W →ₗ⋆[ℂ] W
  form : ∀ x y, H.B x y = witt C D x y
  action : ∀ x, H.J x = (left x.1,C.J x.2.1,right x.2.2)
  symmetry : H.ε = C.ε
  dot : H.d = C.d

namespace WittData

variable {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {s : Kind}
  (Z : WittData C D H)

include Z

theorem left_sq (hs : RowType C s 0) : JSquare (quaternionic s) Z.left := by
  intro u
  have he := congrArg Prod.fst (H.J_sq (u,0,0))
  rw [Z.action,Z.action,Z.symmetry,Z.dot,hs.square] at he
  exact he

theorem right_sq (hs : RowType C s 0) : JSquare (quaternionic s) Z.right := by
  intro w
  have he := congrArg (fun x : U × V × W ↦ x.2.2) (H.J_sq (0,0,w))
  rw [Z.action,Z.action,Z.symmetry,Z.dot,hs.square] at he
  exact he

theorem pairing (u : U) (w : W) : D (Z.left u) (Z.right w) = conj (D u w) := by
  have hh := H.B_J (u,0,0) (0,0,w)
  simp [Z.action,Z.form,witt] at hh
  exact hh

theorem perfect (u : U) (h : ∀ w, D u w = 0) : u = 0 := by
  have he : (u,0,0) = (0 : U × V × W) := H.nondegenerate.1 _ fun y ↦ by simp [Z.form,witt,h]
  exact congrArg Prod.fst he

theorem dual (w : W) (h : ∀ u, D u w = 0) : w = 0 := by
  have he : (0,0,w) = (0 : U × V × W) := H.nondegenerate.2 _ fun y ↦ by simp [Z.form,witt,h]
  exact congrArg (fun x : U × V × W ↦ x.2.2) he

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

theorem dim : finrank ℂ W = finrank ℂ U := by
  let P : Parabolic U V W := ⟨0,0,0,0⟩
  have h : P.Compatible C D :=
    ⟨Z.perfect,Z.dual,C.g.zero_mem,by simp [P],by simp [P]⟩
  exact h.dual_dim

theorem corner_exists (hs : RowType C s 0) (B : LinearMap.BilinForm ℂ W)
    (hr : ∀ x y, B (Z.right x) (Z.right y) = conj (B x y)) :
    ∃ T : W →ₗ[ℂ] U, Intertwines Z.right Z.left T ∧ ∀ x y, D (T x) y = B x y := by
  have hi : Function.Injective D := ker_eq_bot.mp <| eq_bot_iff.mpr fun u hu ↦
    Z.perfect _ (fun w ↦ LinearMap.congr_fun (mem_ker.mp hu) w)
  have hd : finrank ℂ U = finrank ℂ (Dual ℂ W) := by rw [Subspace.dual_finrank_eq,Z.dim]
  let e := LinearEquiv.ofBijective D ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let T := e.symm.toLinearMap.comp B
  have he (x y : W) : D (T x) y = B x y := LinearMap.congr_fun (e.apply_symm_apply (B x)) y
  refine ⟨T,?_,he⟩
  intro w
  apply hi
  ext z
  obtain ⟨y,rfl⟩ := (Z.right_sq hs).surjective z
  rw [Z.pairing,he,he,hr]

end WittData

variable [FiniteDimensional ℂ V]

/-- Recover S with the sign specified by A=-S*. -/
def offDiagonal (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ) (A : V →ₗ[ℂ] U) :
    W →ₗ[ℂ] V :=
  -((C.B.flip.toDual C.nondegenerate.flip).symm.toLinearMap.comp (A.dualMap.comp D.flip))

theorem offDiagonal_spec (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (A : V →ₗ[ℂ] U) (v : V) (w : W) :
    C.B v (offDiagonal C D A w) = -D (A v) w := by
  rw [offDiagonal,LinearMap.neg_apply,map_neg]
  exact congrArg Neg.neg (LinearMap.BilinForm.apply_toDual_symm_apply (B := C.B.flip)
    (hB := C.nondegenerate.flip) (A.dualMap (D.flip w)) v)

def assemble (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (N : Module.End ℂ V) (A : V →ₗ[ℂ] U) (T : W →ₗ[ℂ] U) : Parabolic U V W :=
  ⟨N,A,offDiagonal C D A,T⟩

namespace WittData

variable {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {s : Kind}
  (Z : WittData C D H) {A : V →ₗ[ℂ] U} {T : W →ₗ[ℂ] U}

theorem off_real (hA : Intertwines C.J Z.left A) :
    Intertwines Z.right C.J (offDiagonal C D A) := by
  intro w
  apply sub_eq_zero.mp
  apply C.nondegenerate.2
  intro v
  obtain ⟨x,rfl⟩ := C.J_surjective v
  rw [map_sub,C.B_J,offDiagonal_spec,offDiagonal_spec,← hA,Z.pairing,map_neg,sub_self]

include Z

theorem compatible (hn : N ∈ C.g)
    (ht : ∀ w z, D (T w) z + C.ε * D (T z) w = 0) :
    (assemble C D N A T).Compatible C D :=
  ⟨Z.perfect,Z.dual,hn,fun v w ↦ by rw [assemble]; simp [offDiagonal_spec],ht⟩

theorem images (hn : N ∈ C.g) (ha : ker N ⊔ ker A = ⊤) :
    Disjoint (range N) (range (offDiagonal C D A)) := by
  have ht := Z.compatible (A := A) (T := 0) hn (by simp)
  have he : C.B.orthogonal (range (offDiagonal C D A)) = ker A := ht.orthogonal_S
  apply Submodule.disjoint_def.mpr
  intro y hy hz
  apply C.nondegenerate.2
  intro x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ ker N ⊔ ker A by rw [ha]; trivial)
  rw [← orthogonal_range hn] at hu
  rw [← he] at hv
  rw [map_add,LinearMap.add_apply,reflexive C y u (hu _ hy),reflexive C y v (hv _ hz),add_zero]

theorem realize (hn : RealElement C N) (hA : Intertwines C.J Z.left A)
    (hT : Intertwines Z.right Z.left T)
    (hr : (assemble C D N A T).Representative C D (orthogonal s)) :
    (assemble C D N A T).WittBlock C D (orthogonal s) H := by
  refine ⟨⟨hr,Z.form,Z.symmetry,?_,?_⟩,Z.dot,?_⟩
  · intro x
    simp only [Z.action,assemble,block_apply,map_add,map_zero]
    rw [hA,hT,hn.real,Z.off_real hA]
  · intro x hx
    rw [mem_axis,Z.action,mem_axis.mp hx]
    simp
  · intro z
    rw [Z.action]

end WittData
end BMSZ.Orbit.Parabolic
