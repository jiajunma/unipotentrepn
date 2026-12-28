import CombUnipotent.Theory.SiegelPropagationVanish

/-! # Uniqueness of paired polynomial highest vectors -/

noncomputable section

namespace BMSZ.Theory.SiegelPropagation
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}

open SiegelRegular

def translates (f : H Q → ℂ) :=
  Submodule.span ℂ (Set.range fun k ↦ right k f)

theorem inside (f : H Q → ℂ) : f ∈ translates f := by
  apply Submodule.subset_span
  exact ⟨1,funext fun a ↦ by simp only [right_apply,mul_one]⟩

theorem stable (f : H Q → ℂ) : Invariant true (translates f) := by
  intro Y
  suffices translates f ≤ (translates f).comap (right Y) from fun _ h ↦ this h
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  apply Submodule.subset_span (s := Set.range fun k ↦ right k f)
  exact ⟨Y*k,funext fun a ↦ by simp only [right_apply,mul_assoc]⟩

theorem polynomial (hu : Q.Jᴴ = Q.T) (hf : Expression f) : Bounded f := by
  obtain ⟨_,V,hV,h⟩ := hf.finite
  have hv : translates f ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  let _ := Submodule.finiteDimensional_of_le hv
  refine ⟨translates f, inferInstance, (stable f).differential hu ?_, inside f⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact (hf.translate k).mem

theorem unique_polynomial (hu : Q.Jᴴ = Q.T) (gen : Generated Q)
    (hf : Expression f) (hg : Expression g)
    (hp : Peak true μ f) (hq : Peak true μ g)
    (hl : Upper false f) (hm : Upper false g) (hn : g ≠ 0) :
    f = (f 1 / g 1) • g :=
  proportional hu gen hf.mem hg.mem (polynomial hu hf) (polynomial hu hg) hp hq hl hm hn

end BMSZ.Theory.SiegelPropagation
