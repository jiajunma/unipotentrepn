import CombUnipotent.Analysis.IntegralPolarStabilizer

/-! # Algebraic induction and the full homogeneous-space isomorphism -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

universe u
variable {E : Type u} {V G F T : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup T] [Module ℂ T] {Q : ClassicalSpace V} {s : Cover G Q}
  {f : G → E} {h : G → F}

variable {L : Type*} [Group L] {i : L →* G} {D : G →* Module.End ℂ E}
  {U : Submodule ℂ E} {p : Module.End ℂ E}

open Polarized

def induced (s : Cover G Q) (i : L →* G) (σ : L →* Module.End ℂ F) :
    Submodule ℂ (G → F) where
  carrier := {f | (∀ φ : Dual ℂ F, (fun g ↦ φ (f g)) ∈ matrixPolynomials s) ∧
    ∀ l g, f (i l * g) = σ l (f g)}
  zero_mem' := ⟨fun φ ↦ by simp only [Pi.zero_apply,map_zero]; exact matrixConstants _ _, by simp⟩
  add_mem' := by
    rintro f g ⟨hf,h1⟩ ⟨hg,h2⟩
    refine ⟨fun φ ↦ ?_,fun l h ↦ by simp only [Pi.add_apply,h1,h2,map_add]⟩
    obtain ⟨p,hp⟩ := hf φ
    obtain ⟨q,hq⟩ := hg φ
    exact ⟨p+q,fun x ↦ by simp only [Pi.add_apply,map_add,hp,hq]⟩
  smul_mem' := by
    rintro c f ⟨hf,h1⟩
    refine ⟨fun φ ↦ ?_,fun l h ↦ by simp only [Pi.smul_apply,h1,map_smul]⟩
    obtain ⟨p,hp⟩ := hf φ
    exact ⟨C c * p,fun x ↦ by simp only [Pi.smul_apply,map_mul,eval_C,map_smul,hp,smul_eq_mul]⟩

variable {σ : L →* Module.End ℂ F} {ev : E →ₗ[ℂ] F}

def algebraicInduction (h : Sections D σ ev) (hs : h.regular = matrixPolynomials s)
    (hd : OrbitFibre.Algebraic s D) : E ≃ₗ[ℂ] induced s h.incl σ := by
  let J : E →ₗ[ℂ] G → F := LinearMap.pi (fun g ↦ ev.comp (D g))
  have hj (v) : J v ∈ induced s h.incl σ := by
    refine ⟨fun φ ↦ ?_,fun l g ↦ ?_⟩
    · obtain ⟨P,hP,hp⟩ := hd v
      obtain ⟨p,hh⟩ := hP.profile (φ.comp ev)
      exact ⟨p,fun g ↦ by simp only [hh,hp]; rfl⟩
    change ev (D (h.incl l * g) v) = σ l (ev (D g v))
    rw [map_mul,mul_apply_eq_comp,h.covariant]
  apply LinearEquiv.ofBijective (J.codRestrict _ hj)
  constructor
  · intro u v he
    exact h.faithful u v (fun g ↦ congrFun (congrArg Subtype.val he) g)
  rintro ⟨f,hf,hv⟩
  obtain ⟨u,hu⟩ := h.induced f (by rw [hs]; exact hf) hv
  exact ⟨u,Subtype.ext (funext hu)⟩

theorem induction_translate (h : Sections D σ ev) (hs : h.regular = matrixPolynomials s)
    (hd : OrbitFibre.Algebraic s D) (g k : G) (v : E) :
    (algebraicInduction h hs hd (D k v)).val g = (algebraicInduction h hs hd v).val (g*k) := by
  change ev (D g (D k v)) = ev (D (g*k) v)
  rw [map_mul,mul_apply_eq_comp]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
