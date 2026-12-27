import CombUnipotent.Cartans.RealParameterSpGrade

/-! # The split eigenvalues of compact Cartan elements are precisely their signs -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

theorem compact_unit (g : H) (hg : g.val ∈ C.compactGroup) (i : LinesOf t k 0 A) :
    (p.torus g).val i * conj ((p.torus g).val i) = 1 := by
  obtain ⟨x,hx⟩ := p.P.map.surjective (letter i)
  have he : (B).space.h (p.P.map (g.val x)) (p.P.map (g.val x)) =
      (B).space.h (p.P.map x) (p.P.map x) := by
    rw [p.P.h,p.P.h]
    exact (C.mem_compactGroup.mp hg).2 x x
  have h0 : (B).space.h (letter i) (letter i) = 1 := ((B).data.unit _ _).trans (ite_eq_left rfl)
  rw [p.torus_apply,hx,Change.letter_scale,h0] at he
  rw [ClassicalSpace.h,map_smul (B).space.L,map_smulₛₗ (B).space.J,LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right] at he
  change _ * (_ * (B).space.h (letter i) (letter i)) = 1 at he
  rwa [h0,mul_one] at he

theorem compact_split (g : H) (hg : g.val ∈ C.compactGroup) (a : A) :
    eval (p.torus g) (inr (inr a)) = ((component (p.torus g) a).val : ℂ) := by
  let z := p.torus g
  let i : Axis t k A := inr (inr a)
  have he : eval z i * conj (eval z i) = 1 := compact_unit p g hg (i,false)
  rw [show conj (eval z i) = eval z i from eval_split z a] at he
  change eval z i = _
  change eval z i = (((if (eval z i).re < 0 then -1 else 1 : ℤˣ)).val : ℂ)
  rcases mul_self_eq_one_iff.mp he with h|h <;> norm_num [h]

end BMSZ.Counting.CartanSp.Meta
