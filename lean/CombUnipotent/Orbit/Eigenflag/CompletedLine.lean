import CombUnipotent.Orbit.Eigenflag.LinePolynomial
import CombUnipotent.Orbit.Eigenflag.CompletePolynomialFamily
import CombUnipotent.Orbit.Eigenflag.CompletedCartan
import CombUnipotent.Orbit.Eigenflag.CompletionPointed
import CombUnipotent.Orbit.Eigenflag.CompletedPointAgreement
import CombUnipotent.Orbit.Eigenflag.SeriesComplete

/-! # Series-valued maps of the completed image along ordinary straight lines -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

open AdicCompletion
variable {y : C.g × ℂ}

/-- A series-valued homomorphism realizing ordinary polynomial
restriction to a straight line through the centre. -/
def line_map (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (y : C.g × ℂ)
    (g : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ) : Prop :=
  ∀ a, g (image_class T xs k b a) = expand_at_zero Unit ℂ (line_polynomial b y a)

omit [FiniteDimensional ℂ V] in
theorem completed_line (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hy : ∀ a : ℂ, a • y ∈ incidence_image C T xs k) :
    ∃ g, line_map T xs k b y g := by
  let I := image_equations T xs k b
  have h (f) (hf : f ∈ I) : line_polynomial b y f = 0 :=
    line_zero fun a ↦ mem_image_equations.mp hf _ (hy a)
  let u := Ideal.Quotient.liftₐ I (line_polynomial b y) h
  have hi : (image_origin T xs k b).map u.toRingHom ≤ idealOfVars Unit ℂ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).mp hx
    exact line_point b y ha
  obtain ⟨g,hg⟩ := complete_polynomial_family u hi
  exact ⟨g,fun a ↦ hg (Ideal.Quotient.mk _ a)⟩

omit [FiniteDimensional ℂ V] in
theorem line_map.unique {g l : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ}
    (hg : line_map T xs k b y g) (hl : line_map T xs k b y l) : g = l := by
  have := origin_complete (K := ℂ) (σ := Unit)
  refine completed_point_agreement (IsNoetherian.noetherian _)
    (completion_pointed (IsNoetherian.noetherian _) (origin Unit ℂ) _)
    (completion_pointed (IsNoetherian.noetherian _) (origin Unit ℂ) _) ?_
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (hg a).trans (hl a).symm

omit [FiniteDimensional ℂ V] in
theorem line_map.cartan {g : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ}
    {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
    (hg : line_map T xs k b y g) (he : cartan_action T xs k b e) :
    line_map T xs k b (cartan_base C y) (g.comp e.toAlgHom) := by
  intro a
  change g (e (image_class T xs k b a)) = _
  rw [he.2,hg]
  apply congrArg (expand_at_zero Unit ℂ)
  apply line_eq
  intro c
  rw [cartan_polynomial_eval,map_smul]

omit [FiniteDimensional ℂ V] [Finite τ] in
theorem line_map.scalar {g : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ}
    (hg : line_map T xs k b y g) (hy : y.2 = 1) {s : MvPolynomial τ ℂ}
    (hs : ∀ z, aeval (b z) s = z.2) :
    g (image_class T xs k b s) = MvPowerSeries.X () := by
  have h (a : ℂ) : aeval (b (a • y)) s = a := by
    rw [hs,Prod.smul_snd,hy,smul_eq_mul,mul_one]
  rw [hg,line_X h,expand_at_zero,aeval_X]

end BMSZ.Orbit.Eigenflag
