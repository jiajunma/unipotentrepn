import CombUnipotent.Cayley.Irreducible

/-! # The actual sl₂ intertwining spaces in (9.6) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {t : Normal C}

/-- Intertwiners for all traceless 2 by 2 matrices, independently of
any identification of the multiplicity space. -/
def multiplicity (t : Normal C) (n : ℕ) : Submodule ℂ (Std n →ₗ[ℂ] V) where
  carrier := {f | ∀ a x, t.hom a (f x) = f ((triple n).hom a x)}
  zero_mem' := by intro a x; simp
  add_mem' := by
    intro f g hf hg a x
    rw [LinearMap.add_apply,map_add,hf a,hg a,LinearMap.add_apply]
  smul_mem' := by
    intro c f hf a x
    rw [LinearMap.smul_apply,map_smul,hf a,LinearMap.smul_apply]

abbrev Mult (t : Normal C) (n : ℕ) := ↥(multiplicity t n)

theorem mem_iff (f : Std n →ₗ[ℂ] V) : f ∈ multiplicity t n ↔
    (∀ x, t.H (f x) = f (neutral n x)) ∧
    (∀ x, t.E (f x) = f (shift n x)) ∧ ∀ x, t.F (f x) = f (lowering n x) := by
  constructor
  · intro h
    have h' : ∀ a x, t.hom a (f x) = f ((triple n).hom a x) := h
    exact ⟨by simpa only [map_H] using! h' Sl.H,by simpa only [map_E] using! h' Sl.E,
      by simpa only [map_F] using! h' Sl.F⟩
  · rintro ⟨hh,he,hf⟩ a x
    simp only [Normal.hom_apply,Normal.action,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,hh,he,hf]
    rfl

theorem on_H (f : Mult t n) (x : Std n) :
    t.H (f.val x) = f.val (neutral n x) :=
  ((mem_iff f.val).mp f.prop).1 x

theorem on_E (f : Mult t n) (x : Std n) :
    t.E (f.val x) = f.val (shift n x) :=
  ((mem_iff f.val).mp f.prop).2.1 x

theorem on_F (f : Mult t n) (x : Std n) :
    t.F (f.val x) = f.val (lowering n x) :=
  ((mem_iff f.val).mp f.prop).2.2 x

def value (t : Normal C) {n : ℕ} (u : Std n) : Mult t n →ₗ[ℂ] V where
  toFun f := f.val u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def highest (t : Normal C) (n : ℕ) : Mult t n →ₗ[ℂ] V := value t (bin 0)

theorem highest_apply (f : Mult t n) : highest t n f = f.val (bin 0) := rfl

theorem killed (f : Mult t n) : t.E (highest t n f) = 0 := by
  rw [highest_apply,on_E,first_zero,map_zero]

theorem eigen (f : Mult t n) : t.H (highest t n f) = (n : ℂ) • highest t n f := by
  rw [highest_apply,on_H,neutral_first,map_smul]

theorem highest_injective : Function.Injective (highest t n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have ha (i : Fin n) x (hx : f.val x = 0) : f.val ((factor i)⁻¹ • lowering n x) = 0 := by
    rw [map_smul,← on_F,hx,map_zero,smul_zero]
  apply Subtype.ext
  apply (Pi.basisFun ℂ (Fin (n+1))).ext
  intro j
  rw [Pi.basisFun_apply,← bin_eq]
  exact all_bins (p := fun x ↦ f.val x = 0) hf ha j

theorem different (D : ClassicalSpace V) {m : ℕ} (h : m ≠ n) :
    Subsingleton (Mult (Block.standard D m) n) := by
  have he (f : Mult (Block.standard D m) n) : highest (Block.standard D m) n f = 0 :=
    other_weight (killed f) (eigen f) h
  exact ⟨fun f g ↦ highest_injective ((he f).trans (he g).symm)⟩

theorem on_power (f : Mult t n) (x : Std n) (j : ℕ) :
    (t.E^j) (f.val x) = f.val ((shift n ^ j) x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,on_E]

theorem vanishing {l : ℕ} (h : t.E^l = 0) (hl : l ≤ n) : Subsingleton (Mult t n) := by
  have he (f : Mult t n) : highest t n f = 0 := by
    rw [highest_apply,bin,← ends n,← on_power,pow_eq_zero_of_le hl h,LinearMap.zero_apply]
  exact ⟨fun f g ↦ highest_injective ((he f).trans (he g).symm)⟩

end St

end BMSZ.Cayley
