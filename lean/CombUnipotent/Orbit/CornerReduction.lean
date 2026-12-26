import CombUnipotent.Orbit.ParabolicSlice

/-! # Eliminating the mixed terms in the corner of (A.4) -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A : V →ₗ[ℂ] U}
  {T : W →ₗ[ℂ] U} {s : Kind} {L : Submodule ℂ V}

namespace WittData
variable (Z : WittData C D H)
include Z

/-- Polarization relative to the kernel of S. The real map F factors
through S even if the restriction of the corner is degenerate. -/
theorem polarize (hs : RowType C s 0) (ha : Intertwines C.J Z.left A)
    (ht : Intertwines Z.right Z.left T) (hc : ∀ x y, D (T x) y + C.ε * D (T y) x = 0) :
    ∃ (p : Module.End ℂ W) (F : W →ₗ[ℂ] U),
      (∀ w, p w ∈ ker (offDiagonal C D A)) ∧ (∀ w ∈ ker (offDiagonal C D A), p w = w) ∧
      Intertwines Z.right Z.left F ∧ ker (offDiagonal C D A) ≤ ker F ∧
      ∀ w z, D (T w) z + D (F w) z - C.ε * D (F z) w = D (T (p w)) (p z) := by
  obtain ⟨p,hp,hi,hf⟩ := (Z.right_sq hs).projection (Z.off_real ha).ker
  let G : LinearMap.BilinForm ℂ W := (2 : ℂ)⁻¹ • BilinForm.comp (D.comp T) (p - 1) (1 + p)
  have hg (w z) : G w z = (2 : ℂ)⁻¹ * D (T (p w - w)) (z + p z) := rfl
  have hj (w z) : G (Z.right w) (Z.right z) = conj (G w z) := by
    rw [hg,hg,← hp,← hp,← map_sub,← map_add,← ht,Z.pairing,map_mul,map_inv₀,map_ofNat]
  obtain ⟨F,hF,he⟩ := Z.corner_exists hs G hj
  refine ⟨p,F,hi,hf,hF,fun w hw ↦ mem_ker.mpr (Z.perfect _ fun z ↦ ?_),fun w z ↦ ?_⟩
  · rw [he,hg,hf _ hw]; simp
  · rw [he,he,hg,hg]
    simp only [map_sub,map_add,LinearMap.sub_apply]
    linear_combination (1/2 : ℂ) * hc w z + (1/2 : ℂ) * hc (p w) z -
      (1/2 : ℂ) * hc w (p z) - (1/2 : ℂ) * hc (p w) (p z)

/-- A second unipotent transformation fixes S and replaces the
corner by its restriction to ker S, extended by zero. -/
theorem to_corner (hs : RowType C s 0) (hn : RealElement C N)
    (hx : RealElement H (assemble C D N A T).block)
    (hd : Disjoint (range N) (range (offDiagonal C D A))) :
    ∃ T' : W →ₗ[ℂ] U, Over H (assemble C D N A T).block (assemble C D N A T').block ∧
      (assemble C D N A T').Extended ∧
      ∀ w ∈ ker (offDiagonal C D A), ∀ z ∈ ker (offDiagonal C D A), D (T' w) z = D (T w) z := by
  obtain ⟨ha,ht,hc⟩ := Z.raw hx
  obtain ⟨p,F,hi,hp,hF,hk,hg⟩ := Z.polarize hs ha ht hc
  obtain ⟨B,hb,hb₀,hb₁⟩ := Z.lift_S hs hn ha hd hF hk
  let T' := T + B ∘ₗ offDiagonal C D A - A ∘ₗ offDiagonal C D B
  have he (w z) : D (T' w) z = D (T (p w)) (p z) := by
    have h : D (A (offDiagonal C D B w)) z = C.ε * D (F z) w := by
      apply neg_injective
      rw [← offDiagonal_spec,C.B_swap,offDiagonal_spec,hb₁,mul_neg]
    rw [show T' w = T w + B (offDiagonal C D A w) - A (offDiagonal C D B w) from rfl,hb₁,
      map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,h,hg]
  refine ⟨T',Z.shear_over hn.skew hb (fun v ↦ by rw [hb₀,add_zero]) T,?_,fun w hw z hz ↦ ?_⟩
  · refine top_unique fun w _ ↦ Submodule.mem_sup.mpr ⟨p w,hi w,w - p w,?_,by abel⟩
    change T' (w - p w) = 0
    apply Z.perfect
    intro z
    rw [he,map_sub,hp _ (hi w),sub_self,map_zero,map_zero,LinearMap.zero_apply]
  · rw [he,hp _ hw,hp _ hz]

theorem normalize (hs : RowType C s 0) (hn : RealElement C N)
    (hx : RealElement H (assemble C D N A T).block) (hL : Slice C N L) :
    ∃ (A' : V →ₗ[ℂ] U) (T' : W →ₗ[ℂ] U),
      Over H (assemble C D N A T).block (assemble C D N A' T').block ∧
      range (offDiagonal C D A') ≤ L ∧ (assemble C D N A' T').Extended ∧
      ∀ v ∈ ker N, A' v = A v := by
  obtain ⟨A',T',he,hl,ha⟩ := Z.to_slice hs hn hx hL
  obtain ⟨T'',hf,hf',_⟩ := Z.to_corner hs hn (he.real hx) (hL.compl.disjoint.mono_right hl)
  exact ⟨A',T'',he.trans hf,hl,hf',ha⟩

end WittData
end BMSZ.Orbit.Parabolic
