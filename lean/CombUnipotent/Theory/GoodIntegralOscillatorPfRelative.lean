import CombUnipotent.Theory.GoodIntegralOscillatorPfMotion
import CombUnipotent.Theory.GoodIntegralOscillatorPfSkew
import CombUnipotent.Theory.GoodIntegralOscillatorPfNonzero

/-! # The skew alternant transforms by the determinant -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

variable {J : ι → Prop} (e : α ↪ ι) (h : ∀ i, J i ↔ i ∈ Set.range e)

omit [Fintype ι] [Fintype α] in
include h in
theorem in_range (t : Point ι) : J t.1 ↔ t ∈ Set.range (lift e) := by
  rw [h]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(i,t.2),Prod.ext hi rfl⟩
  rintro ⟨a,rfl⟩
  exact ⟨a.1,rfl⟩

include h in
theorem relative : Relative J (raw (lift e)) := by
  refine ⟨alternating _,?_,?_,?_⟩
  · intro t ht
    exact support (fun x hx ↦ ht ((in_range e h _).mpr ⟨x,hx⟩))
  · intro r t hr ht hn
    rw [at_alternant (injective e) _ _ ((in_range e h t).mp ht)]
    obtain ⟨a,rfl⟩ := (in_range e h r).mp hr
    obtain ⟨b,rfl⟩ := (in_range e h t).mp ht
    refine duplicate (fun he : a = b ↦ hn (congrArg _ he)) ?_
    simp [replace,hn]
  intro r hr
  rw [at_alternant (injective e) _ _ ((in_range e h r).mp hr)]
  have h₁ : replace r r ∘ lift e = lift e := by
    funext x
    rw [Function.comp_apply,replace]
    split
    · exact (by assumption : lift e x = r).symm
    rfl
  rw [h₁]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
