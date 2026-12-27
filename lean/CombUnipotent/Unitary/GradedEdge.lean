import CombUnipotent.Unitary.GradedTranspose

/-! # The graded contractions on the annihilator polarization -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

variable {C : Sides V} {D : Sides W} {A : W →ₗ[ℂ] V} {B : V →ₗ[ℂ] W}

/-- In the ordinary tensor polarization the map from the small dual
space to the large space changes sides, and the reverse map preserves
sides. The small moment on the original space is the transpose of BA. -/
structure Edge (C : Sides V) (D : Sides W) (A : W →ₗ[ℂ] V) (B : V →ₗ[ℂ] W) : Prop where
  flip : ∀ b y, C.p (!b) (A y) = A (D.p b y)
  same : ∀ b x, D.p b (B x) = B (C.p b x)

namespace Edge
variable (h : Edge C D A B)

include h in
theorem odd_left : Reverses C (A.comp B) := by
  intro b x
  rw [comp_apply,comp_apply,h.flip,h.same]

include h in
theorem odd_right : Reverses D (B.comp A) := by
  intro b y
  rw [comp_apply,comp_apply,h.same,h.flip]

theorem maximal [FiniteDimensional ℂ W] (hd : finrank ℂ (range (A.comp B)) = finrank ℂ W) :
    Function.Injective A ∧ Function.Surjective B := by
  have h₁ := Submodule.finrank_mono (range_comp_le_range B A)
  have h₂ := A.finrank_range_add_finrank_ker
  constructor
  · rw [← ker_eq_bot,← Submodule.finrank_eq_zero]
    omega
  · rw [← range_eq_top]
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,← hd,range_comp]
    exact Submodule.finrank_map_le _ _

theorem shift (A : W →ₗ[ℂ] V) (B : V →ₗ[ℂ] W) (i : ℕ) :
    (A.comp B)^(i+1) = A.comp (((B.comp A)^i).comp B) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',ih,pow_succ' (B.comp A),Module.End.mul_eq_comp,
      Module.End.mul_eq_comp]
    rfl

include h in
theorem projected (i : ℕ) (b : Bool) :
    ((A.comp B)^(i+1)).comp (C.p b) =
      A.comp ((((B.comp A)^i).comp (D.p b)).comp B) := by
  ext x
  simp only [shift,comp_apply,h.same]

include h in
theorem rank [FiniteDimensional ℂ W]
    (hd : finrank ℂ (range (A.comp B)) = finrank ℂ W) (i : ℕ) (b : Bool) :
    finrank ℂ (image C (A.comp B) (i+1) b) =
      finrank ℂ (image D (B.comp A) i b) := by
  obtain ⟨ha,hb⟩ := maximal hd
  have hi := Parabolic.dim_image (image D (B.comp A) i b) A
  rw [ker_eq_bot.mpr ha,bot_inf_eq,finrank_bot,add_zero] at hi
  have he : image C (A.comp B) (i+1) b = (image D (B.comp A) i b).map A := by
    rw [image,h.projected,range_comp,range_comp_of_range_eq_top _ (range_eq_top.mpr hb)]
    rfl
  rw [he,hi]

include h in
theorem ranks_step [FiniteDimensional ℂ W]
    (hd : finrank ℂ (range (A.comp B)) = finrank ℂ W) (i : ℕ) :
    ranks C (A.comp B) (i+1) = ranks D (B.comp A) i :=
  Prod.ext (h.rank hd i true) (h.rank hd i false)

end Edge

end BMSZ.TypeA.Induction.Graded
