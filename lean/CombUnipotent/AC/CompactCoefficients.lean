import CombUnipotent.AC.CompactDifferences
import CombUnipotent.AC.LocalAction

/-! # Regular scalar coefficients on tensor products, subspaces and images -/

noncomputable section
namespace BMSZ.AC.Compact
open Module Analysis.SectionTen.Moment OrbitFibre ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {a : G → Module.End ℂ X} {b : G → Module.End ℂ Y}

/-- Only regularity of scalar coefficients is needed by the preimage test. -/
def Coefficients (s : Cover G Q) (a : G → Module.End ℂ X) : Prop :=
  ∀ x : X, ∀ l : Dual ℂ X, (fun g ↦ l (a g x)) ∈ CoverRing.ring s

theorem of_local (h : Mixed.LocallyAlgebraic s a) : Coefficients s a :=
  fun x ↦ (h x).2

theorem Coefficients.restrict (hb : Coefficients s b) {f : X →ₗ[ℂ] Y}
    (hf : Function.Injective f) (he : ∀ g x, f (a g x) = b g (f x)) : Coefficients s a := by
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro x l
  have h (v : X) : p (f v) = v := DFunLike.congr_fun hp v
  have hz := hb (f x) (l.comp p)
  simp only [LinearMap.comp_apply,← he,h] at hz
  exact hz

theorem Coefficients.image (ha : Coefficients s a) {f : X →ₗ[ℂ] Y}
    (hf : Function.Surjective f) (he : ∀ g x, f (a g x) = b g (f x)) : Coefficients s b := by
  rintro y l
  obtain ⟨x,rfl⟩ := hf y
  simpa only [LinearMap.comp_apply,he] using ha x (l.comp f)

open TensorProduct

theorem Coefficients.tmul (ha : Mixed.LocallyAlgebraic s a) (hb : Coefficients s b)
    (x : X) (y : Y) (l : Dual ℂ (X ⊗[ℂ] Y)) :
    (fun g ↦ l (a g x ⊗ₜ[ℂ] b g y)) ∈ CoverRing.ring s := by
  obtain ⟨⟨U,hU,hu⟩,hc⟩ := ha x
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let e := Module.finBasis ℂ U
  let c := fun i ↦ (e.coord i).comp p
  let d := fun i ↦ l.comp (TensorProduct.mk ℂ X Y (e i).val)
  have he (g : G) : a g x = ∑ i, c i (a g x) • (e i).val := by
    have eq : p (a g x) = (⟨a g x,hu g⟩ : U) := DFunLike.congr_fun hp ⟨_,hu g⟩
    simpa only [c,LinearMap.comp_apply,Basis.coord_apply,eq,map_sum,map_smul,Submodule.subtype_apply]
      using (congrArg U.subtype (e.sum_repr (p (a g x)))).symm
  have hh (g : G) : l (a g x ⊗ₜ[ℂ] b g y) =
      ∑ i, c i (a g x) * d i (b g y) := by
    conv_lhs => rw [he g]
    simp only [sum_tmul,← smul_tmul',map_sum,map_smul,smul_eq_mul]
    rfl
  rw [funext hh,show (fun g ↦ ∑ i, c i (a g x) * d i (b g y)) =
      ∑ i, fun g ↦ c i (a g x) * d i (b g y) from by ext; simp]
  exact Subalgebra.sum_mem _ fun i _ ↦ (CoverRing.ring s).mul_mem (hc (c i)) (hb y (d i))

theorem Coefficients.tensor (ha : Mixed.LocallyAlgebraic s a) (hb : Coefficients s b)
    {c : G → Module.End ℂ (X ⊗[ℂ] Y)}
    (he : ∀ g x y, c g (x ⊗ₜ[ℂ] y) = a g x ⊗ₜ[ℂ] b g y) : Coefficients s c := by
  intro z l
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [he]; exact hb.tmul ha x y l
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact (CoverRing.ring s).add_mem h₁ h₂

end BMSZ.AC.Compact
