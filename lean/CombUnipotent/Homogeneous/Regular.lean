import CombUnipotent.Analysis.IntegralCycleReflectionStabilizer

/-! # Polynomial families on the cover and on its subgroups -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

open MvPolynomial

variable {X ι κ V W Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y] {r : X → ι → ℂ}

/-- Polynomiality in the given coordinates. No section of the coordinate map is needed. -/
def Poly (r : X → ι → ℂ) (f : X → V) : Prop := ∃ F, Expression F ∧ ∀ x, F (r x) = f x

def Family (r : X → ι → ℂ) (f : X → V →ₗ[ℂ] W) : Prop :=
  ∀ v, Poly r (fun x ↦ f x v)

namespace Poly

theorem constant (v : V) : Poly r (fun _ ↦ v) := ⟨_,Expression.constant _,fun _ ↦ rfl⟩

theorem add {f g : X → V} (hf : Poly r f) (hg : Poly r g) : Poly r (fun x ↦ f x + g x) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hd⟩ := hg
  exact ⟨_,hF.add hG,fun x ↦ by rw [he,hd]⟩

theorem smul {f : X → ℂ} {g : X → V} (hf : Poly r f) (hg : Poly r g) :
    Poly r (fun x ↦ f x • g x) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hd⟩ := hg
  exact ⟨_,Expression.pair (LinearMap.lsmul ℂ V) hF hG,fun x ↦ by rw [he,hd];rfl⟩

theorem coord (i : ι) : Poly r (fun x ↦ r x i) :=
  ⟨_,Expression.pure (MvPolynomial.X i) (1 : ℂ),fun _ ↦ by simp⟩

theorem subst {p : X → κ → ℂ} (h : ∀ i, Poly r (fun x ↦ p x i))
    (q : MvPolynomial κ ℂ) : Poly r (fun x ↦ eval (p x) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact constant _
  | add _ _ hi hj => simp only [map_add]; exact hi.add hj
  | mul_X _ i hi => simp only [map_mul,eval_X]; exact hi.smul (h i)

theorem pull {Z : Type*} {s : Z → κ → ℂ} {f : Z → V} (hf : Poly s f)
    (a : X → Z) (ha : ∀ i, Poly r (fun x ↦ s (a x) i)) : Poly r (fun x ↦ f (a x)) := by
  obtain ⟨F,hF,he⟩ := hf
  simp only [← he]
  clear he
  induction hF with
  | pure q v => exact (subst ha q).smul (constant _)
  | add _ _ h k => exact h.add k

end Poly

namespace Family

theorem constant (a : V →ₗ[ℂ] W) : Family r (fun _ ↦ a) := fun _ ↦ Poly.constant _

theorem apply {f : X → V →ₗ[ℂ] W} (hf : Family r f) {g : X → V} (hg : Poly r g) :
    Poly r (fun x ↦ f x (g x)) := by
  obtain ⟨F,hF,he⟩ := hg
  simp only [← he]
  clear he
  induction hF with
  | pure q v => simp only [map_smul]; exact (Poly.subst (p := r) Poly.coord q).smul (hf v)
  | add _ _ h k => simp only [map_add]; exact h.add k

theorem comp {f : X → V →ₗ[ℂ] W} {g : X → W →ₗ[ℂ] Y} (hg : Family r g)
    (hf : Family r f) : Family r (fun x ↦ g x ∘ₗ f x) := fun v ↦ hg.apply (hf v)

theorem pull {Z : Type*} {s : Z → κ → ℂ} {f : Z → V →ₗ[ℂ] W} (hf : Family s f)
    (a : X → Z) (ha : ∀ i, Poly r (fun x ↦ s (a x) i)) : Family r (fun x ↦ f (a x)) :=
  fun v ↦ (hf v).pull a ha

end Family

end BMSZ.Homogeneous
