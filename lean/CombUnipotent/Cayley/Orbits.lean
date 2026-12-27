import CombUnipotent.Cayley.Labels

/-! # The geometric orbit sets on the two sides of Kostant–Sekiguchi -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart}

namespace KS

theorem conj_eq {A B : Module.End ℂ V} {f : V ≃ₗ[ℂ] V} :
    f.conj A = B ↔ ∀ x, B (f x) = f (A x) := by
  constructor
  · rintro rfl x
    rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply]
  · intro h
    ext y
    rw [LinearEquiv.conj_apply_apply,← h,f.apply_symm_apply]

def orbit (G : Subgroup (V ≃ₗ[ℂ] V)) (A : Module.End ℂ V) : Set (Module.End ℂ V) :=
  {B | ∃ g ∈ G, g.conj A = B}

variable {G : Subgroup (V ≃ₗ[ℂ] V)} {A B : Module.End ℂ V}

theorem mem (G : Subgroup (V ≃ₗ[ℂ] V)) (A : Module.End ℂ V) : A ∈ orbit G A :=
  ⟨1,G.one_mem,rfl⟩

theorem trans {D : Module.End ℂ V} (h : B ∈ orbit G A) (k : D ∈ orbit G B) : D ∈ orbit G A := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hd⟩ := k
  refine ⟨g*f,G.mul_mem hg hf,conj_eq.mpr fun x ↦ ?_⟩
  exact ((conj_eq.mp hd) (f x)).trans (congrArg g ((conj_eq.mp he) x))

theorem symm (h : B ∈ orbit G A) : A ∈ orbit G B := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f⁻¹,G.inv_mem hf,conj_eq.mpr fun x ↦ ?_⟩
  change A (f.symm x) = f.symm (B x)
  rw [← he,LinearEquiv.conj_apply_apply,f.symm_apply_apply]

theorem equal : orbit G A = orbit G B ↔ B ∈ orbit G A :=
  ⟨fun h ↦ h ▸ mem G B,fun h ↦ Set.Subset.antisymm (fun _ ↦ trans (symm h)) (fun _ ↦ trans h)⟩

/-- Actual G-orbits in i times the real Lie algebra. -/
def imaginaryOrbits (C : ClassicalSpace V) : Set (Set (Module.End ℂ V)) :=
  {O | ∃ T, RealElement C T ∧ IsNilpotent T ∧ orbit C.realGroup (imaginary T) = O}

theorem imaginary_iff :
    imaginary B ∈ orbit G (imaginary A) ↔ ∃ f ∈ G, ∀ x, B (f x) = f (A x) := by
  simp only [orbit,Set.mem_ofPred_eq,imaginary,map_smul,
    smul_right_inj I_ne_zero,conj_eq]

end KS

end BMSZ.Cayley
