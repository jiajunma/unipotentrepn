import CombUnipotent.Orbit.ParabolicShear

/-! # Moving an arbitrary real element of (A.4) into the slice (A.7) -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A : V →ₗ[ℂ] U}
  {T : W →ₗ[ℂ] U} {s : Kind} {L : Submodule ℂ V}

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem Over.real {X Y : Module.End ℂ (U × V × W)} (h : Over H X Y) (hx : RealElement H X) :
    RealElement H Y := by
  obtain ⟨_,he,_⟩ := h
  exact he.realElement hx

namespace WittData
variable (Z : WittData C D H)
include Z

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem raw (hx : RealElement H (assemble C D N A T).block) :
    Intertwines C.J Z.left A ∧ Intertwines Z.right Z.left T ∧
    ∀ w z, D (T w) z + C.ε * D (T z) w = 0 := by
  refine ⟨fun v ↦ ?_,fun w ↦ ?_,fun w z ↦ ?_⟩
  · simpa [Z.action,assemble] using congrArg Prod.fst (hx.real (0,v,0))
  · simpa [Z.action,assemble] using congrArg Prod.fst (hx.real (0,0,w))
  · simpa [Z.form,witt,assemble] using hx.skew (0,0,w) (0,0,z)

theorem to_slice (hs : RowType C s 0) (hn : RealElement C N)
    (hx : RealElement H (assemble C D N A T).block) (hL : Slice C N L) :
    ∃ (A' : V →ₗ[ℂ] U) (T' : W →ₗ[ℂ] U),
      Over H (assemble C D N A T).block (assemble C D N A' T').block ∧
      range (offDiagonal C D A') ≤ L ∧ ∀ v ∈ ker N, A' v = A v := by
  obtain ⟨p,hp,hk,hz⟩ := hL.retraction hn hs
  let A' := A ∘ₗ p
  have ha := (Z.raw hx).1
  have ha' : Intertwines C.J Z.left (A' - A) := by
    intro x
    rw [LinearMap.sub_apply,map_sub,ha.comp hp,ha]
    rfl
  have hf (v) (hv : v ∈ ker N) : A' v = A v := by rw [show A' v = A (p v) from rfl,hk v hv]
  have hh : ker N ≤ ker (A' - A) := fun v hv ↦ mem_ker.mpr (sub_eq_zero.mpr (hf v hv))
  obtain ⟨B,hb,he⟩ := Intertwines.factor hn.real ha' (JSquare.of_classical hs.square)
    (Z.left_sq hs) hh
  refine ⟨A',_,Z.shear_over hn.skew hb (fun v ↦ ?_) T,?_,hf⟩
  · rw [he,LinearMap.sub_apply]; abel
  · rw [← BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C) L]
    rintro _ ⟨w,rfl⟩ v hv
    rw [offDiagonal_spec,show A' v = A (p v) from rfl,hz v hv]
    simp

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
/-- Realize a prescribed value on S while annihilating the image of N. -/
theorem lift_S (hs : RowType C s 0) (hn : RealElement C N) (ha : Intertwines C.J Z.left A)
    (hd : Disjoint (range N) (range (offDiagonal C D A))) {F : W →ₗ[ℂ] U}
    (hf : Intertwines Z.right Z.left F) (hk : ker (offDiagonal C D A) ≤ ker F) :
    ∃ B : V →ₗ[ℂ] U, Intertwines C.J Z.left B ∧ (∀ v, B (N v) = 0) ∧
      ∀ w, B (offDiagonal C D A w) = F w := by
  let S := offDiagonal C D A
  let J : V × W →ₗ⋆[ℂ] V × W :=
    { toFun := fun x ↦ (C.J x.1,Z.right x.2)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hm : Intertwines J C.J (N.coprod S) := by
    rintro ⟨v,w⟩
    change C.J (N v + S w) = N (C.J v) + S (Z.right w)
    rw [map_add,hn.real,Z.off_real ha]
  have hm' : Intertwines J Z.left ((0 : V →ₗ[ℂ] U).coprod F) := by
    rintro ⟨v,w⟩
    change Z.left (0 + F w) = 0 + F (Z.right w)
    rw [zero_add,zero_add,hf]
  have hh : ker (N.coprod S) ≤ ker ((0 : V →ₗ[ℂ] U).coprod F) := by
    rintro ⟨v,w⟩ hv
    have he : N v + S w = 0 := hv
    have hz : S w = 0 := Submodule.disjoint_def.mp hd _
      ⟨-v,by rw [map_neg,eq_neg_of_add_eq_zero_left he,neg_neg]⟩ ⟨w,rfl⟩
    change 0 + F w = 0
    rw [zero_add,mem_ker.mp (hk hz)]
  obtain ⟨B,hb,he⟩ := hm.factor hm' (JSquare.of_classical hs.square) (Z.left_sq hs) hh
  refine ⟨B,hb,fun v ↦ ?_,fun w ↦ ?_⟩
  · simpa using he (v,0)
  · simpa [S] using he (0,w)

end WittData
end BMSZ.Orbit.Parabolic
