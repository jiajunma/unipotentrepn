import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeSeparate

/-! # Products and cyclicity in the span of a matrix family -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

variable {Λ : Type} (p : Λ → Blocks V)

def generated (p : Λ → Blocks V) : Submodule ℂ (Blocks V) :=
  Submodule.span ℂ (Set.range p)

theorem generator_mem (l : Λ) : p l ∈ generated p :=
  Submodule.subset_span (Set.mem_range_self l)

theorem generated_mul (h : ∀ l k, p l * p k ∈ generated p) :
    ∀ a ∈ generated p, ∀ b ∈ generated p, a*b ∈ generated p := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    intro b hb
    induction hb using Submodule.span_induction with
    | mem y hy => obtain ⟨k,rfl⟩ := hy; exact h l k
    | zero => rw [mul_zero]; exact (generated p).zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact (generated p).add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact (generated p).smul_mem c hx
  | zero => intro b _; rw [zero_mul]; exact (generated p).zero_mem
  | add x y _ _ hx hy =>
    intro b hb
    rw [add_mul]
    exact (generated p).add_mem (hx b hb) (hy b hb)
  | smul c x _ hx =>
    intro b hb
    rw [smul_mul_assoc]
    exact (generated p).smul_mem c (hx b hb)

theorem generated_cyclic
    (h : ∀ i, ∀ x : V i, x ≠ 0 →
      Submodule.span ℂ (Set.range fun l ↦ p l i x) = ⊤) :
    Cyclic (generated p) := by
  intro i x hx y
  let f : Blocks V →ₗ[ℂ] V i :=
    ⟨⟨fun a ↦ a i x,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  have htop : Submodule.span ℂ (Set.range fun l ↦ p l i x) ≤ (generated p).map f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact ⟨p l,generator_mem p l,rfl⟩
  rw [h i x hx] at htop
  exact htop (show y ∈ (⊤ : Submodule ℂ (V i)) from trivial)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
