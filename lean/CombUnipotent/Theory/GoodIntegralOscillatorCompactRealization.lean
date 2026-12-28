import CombUnipotent.Theory.GoodIntegralOscillatorCompactShift

/-! # Pfaffian representatives of both endpoints of an adjacent pair -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable {i : Fin n} (h : Adjacent x y i)

theorem shift_exists (x : Fin n → ℤ) (i : Fin n) :
    ∃ a : ℤ, ∀ j, 0 ≤ under x i a j := by
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_min_image x ⟨i,Finset.mem_univ _⟩
  refine ⟨1 - x l,fun j ↦ ?_⟩
  have he := hl j (Finset.mem_univ _)
  rw [under,column]
  split <;> omega

include h in
theorem Adjacent.realize {a : ℤ} (ha : ∀ j, 0 ≤ under x i a j) :
    ∃ p, Model p (under x i a) ∧
      Model (principalPfaffian n i.val * p) (liftWeight x a) ∧
      Model (principalPfaffian n (i.val+1) * p) (liftWeight y a) := by
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_max_image (under x i a) ⟨i,Finset.mem_univ _⟩
  obtain ⟨p,hp⟩ := build (h.lower a) (under x i a l).toNat
    (fun j ↦ ⟨ha j,(hl j (Finset.mem_univ _)).trans (by omega)⟩)
  refine ⟨p,hp,?_,?_⟩
  · rw [← recover x i a]
    exact hp.extend i.isLt.le
  rw [← h.upper a]
  exact hp.extend i.isLt

include h in
theorem Adjacent.pair :
    ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
      0 < (pairing (pderiv (diagonal i) q) p).re := by
  obtain ⟨a,ha⟩ := shift_exists x i
  obtain ⟨r,hr,hp,hq⟩ := h.realize ha
  exact ⟨a,_,_,hp,hq,strictly_positive i hr.flag⟩

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
