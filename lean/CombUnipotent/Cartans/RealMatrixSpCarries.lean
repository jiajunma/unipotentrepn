import CombUnipotent.Cartans.RealMatrixSpTransport

/-! # The character pullback along a monomial intertwiner -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

variable {f : Vec I ≃ₗ[ℂ] Vec I} {e d : Perm I} [DecidableEq I]

def Carries (f : Vec I ≃ₗ[ℂ] Vec I) (e : Perm I) := ∃ c, lineMap f e c

namespace Carries
theorem refl (I : Type) [DecidableEq I] : Carries (1 : Vec I ≃ₗ[ℂ] Vec I) 1 :=
  ⟨fun _ ↦ 1,fun _ ↦ ⟨one_ne_zero,(one_smul _ _).symm⟩⟩

theorem mul {g : Vec I ≃ₗ[ℂ] Vec I} (h : Carries f e) (k : Carries g d) :
    Carries (f * g) (e * d) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨fun i ↦ b i * a (d i),fun i ↦ ⟨mul_ne_zero (hb _).1 (ha _).1,?_⟩⟩
  change f (g (letter i)) = _
  rw [(hb _).2,map_smul,(ha _).2,smul_smul]
  rfl

theorem unique (h : Carries f e) (k : Carries f d) : e = d := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  apply Equiv.ext
  intro i
  by_contra hn
  have he := congrFun ((ha i).2.symm.trans (hb i).2) (e i)
  exact (ha i).1 (by simpa [letter_apply,hn] using he)

variable [Fintype I]

theorem entry {c : I → ℂ} (h : lineMap f e c) (x : Vec I) (i : I) : f x (e i) = c i * x i := by
  have hx : x = ∑ j, x j • letter j := by
    funext k
    simp [letter_apply]
  calc
    _ = f (∑ j, x j • letter j) (e i) := by rw [← hx]
    _ = c i * x i := by
      rw [map_sum,Finset.sum_apply]
      simp [map_smul,fun j ↦ (h j).2,letter_apply,mul_comm]

theorem transport (h : Carries f e) (z w : Vec I) :
    (∀ x, f (scales z x) = scales w (f x)) ↔ z = w ∘ e := by
  obtain ⟨c,hc⟩ := h
  constructor
  · intro he
    funext i
    exact same_value f he (k := e i) (i := i) (by
      rw [entry hc]; simp [letter_apply,(hc i).1])
  · rintro rfl x
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [scales,entry hc,mul_assoc]
end Carries

end BMSZ.Counting.RealMatrix.Standard
