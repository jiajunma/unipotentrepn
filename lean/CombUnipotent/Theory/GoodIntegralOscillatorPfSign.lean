import CombUnipotent.Theory.GoodIntegralOscillatorPfAlternant

/-! # The sign of a permutation preserving ordered pairs -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

def lift (e : α ↪ ι) (x : Point α) : Point ι := (e x.1,x.2)

omit [Fintype α] [Fintype ι] in
theorem injective (e : α ↪ ι) : Function.Injective (lift e) := by
  intro a b h
  exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun p : Point ι ↦ p.2) h)

omit [Fintype ι] in
theorem sign_one (e : α ↪ ι) (σ : Perm (Point α))
    (h : ∀ i, Pivot (lift e (σ (i,false)),lift e (σ (i,true)))) :
    eps σ = 1 := by
  let f (i : α) := (σ (i,false)).1
  have he (i : α) (b : Bool) : σ (i,b) = (f i,b) := by
    cases b
    · exact Prod.ext rfl (h i).2.1
    exact Prod.ext (e.injective (h i).1.symm) (h i).2.2
  have hi : Function.Injective f := by
    intro i j hij
    have hh : σ (i,false) = σ (j,false) := by rw [he,he,hij]
    exact congrArg Prod.fst (σ.injective hh)
  let u := Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have hs : σ = Equiv.prodCongrLeft (fun _ : Bool ↦ u) := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    exact he i b
  rw [eps,hs,sign_prodCongrLeft,Fintype.prod_bool,Int.units_mul_self]
  simp

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
