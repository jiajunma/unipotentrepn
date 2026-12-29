import CombUnipotent.Orbit.ParabolicLeading

/-! # Leading orbits and the transitive range of JAMS A.4 -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {o : Bool}

/-- Orbit equality after forgetting the corner. The two corner entries
are allowed to vary independently in the same real fibre. -/
def LeadingOrbit (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) (A A' : V →ₗ[ℂ] U) :=
  ∃ T T', RealElement H (assemble C D N A T).block ∧
    RealElement H (assemble C D N A' T').block ∧
    SameOrbit C H N (assemble C D N A T).block (assemble C D N A' T').block

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem Diagonal.residual {Z : WittData C D H} {e : (U × V × W) ≃ₗ[ℂ] (U × V × W)}
    {f : U ≃ₗ[ℂ] U} {g : V ≃ₗ[ℂ] V} {k : W ≃ₗ[ℂ] W}
    {P Q : Parabolic U V W} (d : Diagonal Z e f g k)
    (h : Conjugate H H P.block Q.block e) :
    P.residual.map g.toLinearMap = Q.residual := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    change Q.N (g w) = 0 ∧ Q.A (g w) = 0
    rw [d.central h,d.leading h w (mem_ker.mp hw.1),mem_ker.mp hw.1,mem_ker.mp hw.2,
      map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · intro hx
    obtain ⟨v,rfl⟩ := g.surjective x
    have hn : P.N v = 0 := g.injective (by rw [← d.central h,mem_ker.mp hx.1,map_zero])
    have ha : P.A v = 0 := f.injective (by rw [← d.leading h v hn,mem_ker.mp hx.2,map_zero])
    exact ⟨v,⟨hn,ha⟩,rfl⟩

theorem MaxLeading.dim (h : MaxLeading o C N A) :
    finrank ℂ (ker N ⊓ ker A : Submodule ℂ V) = finrank ℂ (ker N) - finrank ℂ U := by
  have hd := dim_image (ker N) A
  rw [inf_comm] at hd
  rcases h with hi|⟨hm,_,_⟩
  · have := Submodule.finrank_le ((ker N).map A)
    rw [hi,finrank_bot] at hd ⊢
    omega
  · rw [hm,finrank_top] at hd
    omega

theorem maxLeading_large (hk : finrank ℂ (ker N) ≤ finrank ℂ U) :
    MaxLeading o C N A ↔ ker N ⊓ ker A = ⊥ :=
  ⟨fun h ↦ Submodule.finrank_eq_zero.mp (h.dim.trans (Nat.sub_eq_zero_of_le hk)),Or.inl⟩

theorem maxLeading_small (hk : finrank ℂ U < finrank ℂ (ker N)) :
    MaxLeading o C N A ↔ (ker N).map A = ⊤ ∧
      Disjoint (ker A) (radical C.B (ker N)) ∧ RegularForm o C.B (ker N ⊓ ker A) := by
  refine ⟨fun h ↦ h.resolve_left (fun hi ↦ ?_),Or.inr⟩
  have hd := h.dim
  rw [hi,finrank_bot] at hd
  omega

namespace WittData
variable (Z : WittData C D H)

theorem leading_iff (hs : RowType C s 0) (hn : RealElement C N)
    (ha : Intertwines C.J Z.left A) (hb : Intertwines C.J Z.left A') :
    LeadingOrbit C D H N A A' ↔
      ∃ g, Conjugate C C N N g ∧
        (ker N ⊓ ker A).map g.toLinearMap = ker N ⊓ ker A' := by
  constructor
  · rintro ⟨T,T',hx,hy,ho⟩
    obtain ⟨e,he,he'⟩ := (Z.over_iff_same ⟨hx,A,T,rfl⟩ ⟨hy,A',T',rfl⟩).mpr ho
    obtain ⟨f,g,k,hd⟩ := Z.diagonal he.toPreserves he'
    exact ⟨g,⟨hd.centre,hd.central he⟩,hd.residual he⟩
  · rintro ⟨g,hg,hk⟩
    obtain ⟨T',ht⟩ := Z.move_leading hs hn ha hb hg hk 0
    have hx := Z.real_leading hn ha
    have hy := ht.real hx
    exact ⟨0,T',hx,hy,(Z.over_iff_same ⟨hx,A,0,rfl⟩ ⟨hy,A',T',rfl⟩).mp ht⟩

theorem transitive (hs : RowType C s 0) (hn : RealElement C N)
    (hk : finrank ℂ (ker N) ≤ finrank ℂ U)
    (ha : Intertwines C.J Z.left A) (hm : MaxLeading (orthogonal s) C N A)
    (hb : Intertwines C.J Z.left A') (hm' : MaxLeading (orthogonal s) C N A') :
    LeadingOrbit C D H N A A' := by
  apply (Z.leading_iff hs hn ha hb).mpr
  refine ⟨LinearEquiv.refl ℂ V,⟨Preserves.refl C,fun _ ↦ rfl⟩,?_⟩
  rw [(maxLeading_large hk).mp hm,(maxLeading_large hk).mp hm',Submodule.map_bot]

end WittData
end BMSZ.Orbit.Parabolic
