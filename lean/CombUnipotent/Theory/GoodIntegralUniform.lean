import CombUnipotent.Theory.GoodIntegralHilbertSpan

/-! # Uniform approximation of Hilbert coefficients by a dense set of tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.Positive
open scoped InnerProductSpace ComplexConjugate

variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : Positive.Action G H)

theorem variation (x y u v : H) (g : G) :
    ‖coeff π x y g - coeff π u v g‖ ≤ ‖x-u‖ * ‖y‖ + ‖u‖ * ‖y-v‖ := by
  have e : coeff π x y g - coeff π u v g =
      ⟪x-u,π g y⟫_ℂ + ⟪u,π g (y-v)⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right,sub_add_sub_cancel]
    rfl
  rw [e]
  apply (norm_add_le _ _).trans
  simpa only [LinearIsometryEquiv.norm_map] using
    add_le_add (norm_inner_le_norm (𝕜 := ℂ) (x-u) (π g y))
      (norm_inner_le_norm (𝕜 := ℂ) u (π g (y-v)))

def matrices (U : Set H) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {f | ∃ x ∈ U, ∃ y ∈ U, f = coeff π x y}

theorem finite {U : Set H} {x y : H} (hx : x ∈ Submodule.span ℂ U)
    (hy : y ∈ Submodule.span ℂ U) : coeff π x y ∈ matrices π U := by
  refine Submodule.span_induction₂ (motive := fun x y _ _ ↦ coeff π x y ∈ matrices π U)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · exact fun x y h k ↦ Submodule.subset_span ⟨x,h,y,k,rfl⟩
  · intro y _
    rw [show coeff π 0 y = 0 by ext g; simp [coeff]]
    exact Submodule.zero_mem _
  · intro x _
    rw [show coeff π x 0 = 0 by ext g; simp [coeff]]
    exact Submodule.zero_mem _
  · intro x y z _ _ _ h k
    rw [show coeff π (x+y) z = coeff π x z + coeff π y z by ext g; simp [coeff,inner_add_left]]
    exact Submodule.add_mem _ h k
  · intro x y z _ _ _ h k
    rw [show coeff π x (y+z) = coeff π x y + coeff π x z by ext g; simp [coeff,inner_add_right]]
    exact Submodule.add_mem _ h k
  · intro r x y _ _ h
    rw [show coeff π (r • x) y = conj r • coeff π x y by ext g; simp [coeff,inner_smul_left]]
    exact Submodule.smul_mem _ _ h
  · intro r x y _ _ h
    rw [show coeff π x (r • y) = r • coeff π x y by ext g; simp [coeff,inner_smul_right]]
    exact Submodule.smul_mem _ _ h

theorem approximate {U : Set H} (h : Dense (Submodule.span ℂ U : Set H))
    (x y : H) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ matrices π U, ∀ g, ‖coeff π x y g - f g‖ < ε := by
  let V := {z : H × H | ‖x-z.1‖ * ‖y‖ + ‖z.1‖ * ‖y-z.2‖ < ε}
  have ho : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hn : V.Nonempty := ⟨(x,y),by simpa [V]⟩
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,k⟩ := (h.prod h).exists_mem_open ho hn
  exact ⟨_,finite π hu hv,fun g ↦ (variation π x y u v g).trans_lt k⟩

end BMSZ.Theory.GoodIntegral
