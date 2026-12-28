import CombUnipotent.Theory.GoodIntegralOscillatorCompactVector

/-! # The two noncompact directions away from the zero walls -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

theorem formula (a : ℤ) (i : Fin n) (hp : Alternating p) :
    jump a i p = (4:ℂ) • direction a i p := by
  rw [jump,expand,direction,edge,raw_entry,mixed_skew _ _ _ hp]
  simp only [smul_eq_C_mul,map_ofNat,map_mul,map_add,map_natCast,map_intCast]
  ring

def Arrow (x y : Fin n → ℤ) (i : Fin n) :=
  ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
    ∀ U : Submodule ℂ (Poly (Slot (Fin n))), Proj.Stable U →
      direction a i p ∈ U → q ∈ U

variable {i : Fin n}

theorem Passage.arrow (h : Passage x y i) : Arrow x y i := by
  obtain ⟨a,p,q,hp,hq,hd⟩ := h
  refine ⟨a,p,q,hp,hq,fun U hu hw ↦ hd U hu ?_⟩
  rw [formula _ _ hp.skew]
  exact U.smul_mem _ hw

theorem arrows (h : Adjacent x y i)
    (he : (x i - 2 * i.val - 1) * (x i - 2 * i.val) ≠ 0) :
    Arrow x y i ∧ Arrow (mirror y) (mirror x) i.rev :=
  ⟨(passages h he).1.arrow,(passages h he).2.arrow⟩

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
