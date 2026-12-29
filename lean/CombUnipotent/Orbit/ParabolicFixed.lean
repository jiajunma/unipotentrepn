import CombUnipotent.Orbit.ParabolicLevi
import CombUnipotent.Orbit.OpenOrbit

/-!
# JAMS A.5(b) and independence of extension in A.6(a)

Subtract the two corner maps before polarizing. Agreement on the
kernel kills the projected corner, so a single shear takes one matrix
to the other. Combining this with the diagonal lift gives both directions
of orbit comparison even for singular restrictions.
-/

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

namespace WittData
variable (Z : WittData C D H)

include Z in
theorem shear_agree (hs : RowType C s 0) (hn : RealElement C N)
    (hr : Disjoint (range N) (range (offDiagonal C D A)))
    (hx : RealElement H (assemble C D N A T).block)
    (hy : RealElement H (assemble C D N A T').block)
    (h : ∀ w ∈ ker (offDiagonal C D A), ∀ z ∈ ker (offDiagonal C D A),
      D (T w) z = D (T' w) z) :
    Over H (assemble C D N A T).block (assemble C D N A T').block := by
  obtain ⟨ha,ht,hc⟩ := Z.raw hx
  obtain ⟨_,ht',hc'⟩ := Z.raw hy
  have hj : Intertwines Z.right Z.left (T - T') := by
    intro w
    rw [LinearMap.sub_apply,map_sub,ht,ht',LinearMap.sub_apply]
  have he (w z) : D ((T - T') w) z + C.ε * D ((T - T') z) w = 0 := by
    simp only [LinearMap.sub_apply,map_sub]
    linear_combination hc w z - hc' w z
  obtain ⟨p,F,hi,_,hF,hk,hg⟩ := Z.polarize hs ha hj he
  obtain ⟨B,hb,hb₀,hb₁⟩ := Z.lift_S hs hn ha hr hF hk
  have hT : T + B ∘ₗ offDiagonal C D A - A ∘ₗ offDiagonal C D B = T' := by
    ext w
    apply sub_eq_zero.mp
    apply Z.perfect
    intro z
    have h' : D (A (offDiagonal C D B w)) z = C.ε * D (F z) w := by
      apply neg_injective
      rw [← offDiagonal_spec,C.B_swap,offDiagonal_spec,hb₁,mul_neg]
    have h₀ := hg w z
    simp only [LinearMap.sub_apply,map_sub,h _ (hi w) _ (hi z),sub_self] at h₀
    simp only [LinearMap.sub_apply,LinearMap.add_apply,comp_apply,map_sub,map_add,hb₁,h']
    linear_combination h₀
  have ho := Z.shear_over hn.skew hb (A := A) (A' := A) (fun v ↦ by rw [hb₀,add_zero]) T
  rwa [hT] at ho

/-- The slice assumption on S implies the required transversality.
Regularity of the corner is only used when passing to the open locus. -/
theorem prop_A_5_b (hs : RowType C s 0) (hn : RealElement C N)
    (hr : Disjoint (range N) (range (offDiagonal C D A)))
    (hx : RealElement H (assemble C D N A T).block)
    (hy : RealElement H (assemble C D N A T').block) :
    Over H (assemble C D N A T).block (assemble C D N A T').block ↔
      CornerOrbit D (Z.off_real (Z.raw hx).1).ker T T' := by
  refine ⟨Z.over_corner hn (Z.raw hx).1 hr hy,fun h ↦ ?_⟩
  obtain ⟨B,hb,he⟩ := Z.lift_corner hs (Z.raw hx).1 h N
  exact hb.trans (Z.shear_agree hs hn hr (hb.real hx) hy he)

include Z in
theorem extension_independent (hs : RowType C s 0) (hn : RealElement C N)
    (hr : Disjoint (range N) (range (offDiagonal C D A)))
    (hx : RealElement H (assemble C D N A T).block)
    (hy : RealElement H (assemble C D N A T').block)
    (h : ∀ w ∈ ker (offDiagonal C D A), ∀ z ∈ ker (offDiagonal C D A),
      D (T w) z = D (T' w) z) :
    RealOrbit H (assemble C D N A T).block (assemble C D N A T').block := by
  obtain ⟨e,he,_⟩ := Z.shear_agree hs hn hr hx hy h
  exact ⟨e,he⟩

end WittData
end BMSZ.Orbit.Parabolic
