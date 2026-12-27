import CombUnipotent.Theory.OrthogonalAverage

/-! # Odd intertwiners between inequivalent representations -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist

namespace Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a b c : T.A}

variable {f : Map T s z a b} {r : S.G}

/-- Two different class representatives have no nonzero morphism.
This condition is only used within one real packet. -/
def Separated (u : Position C S s z) (a b : T.A) :=
  ∀ f : Map T s z a b, (∀ g x, f (u.action a g x) = u.action b g (f x)) → f = 0

theorem Even.odd (hf : Even u f) (h : Separated u a b) : Odd u f := by
  intro g hg x
  have he := h _ (hf.average hg)
  have hz := DFunLike.congr_fun he (u.action a g x)
  change f (u.action a g x) + other u g f (u.action a g x) = 0 at hz
  rwa [other_apply,← act_mul,inv_mul_cancel,act_one,← eq_neg_iff_add_eq_zero] at hz

theorem Odd.injective (ho : Odd u f) (hf : Even u f) (hne : f ≠ 0)
    (ha : T.Irr s z a) : Function.Injective f := by
  have hi : ∀ g x, x ∈ f.ker → u.action a g x ∈ f.ker := by
    intro g x hx
    change f x = 0 at hx
    change f (u.action a g x) = 0
    rcases sign g with h|h
    · rw [hf g h,hx,map_zero]
    · rw [ho g h,hx,map_zero,neg_zero]
  rcases Position.simple (u := u) ha f.ker f.isClosed_ker hi with h|h
  · exact LinearMap.ker_eq_bot.mp h
  · exact (hne (ContinuousLinearMap.ext fun v ↦ Submodule.eq_top_iff'.mp h v)).elim

theorem Odd.comp {p : Map T s z b c} (hf : Even u f) (ho : Odd u f)
    (hp : Even u p) (hq : Odd u p) (g : S.G) x :
    (p.comp f) (u.action a g x) = u.action c g (p.comp f x) := by
  change p (f (u.action a g x)) = u.action c g (p (f x))
  rcases sign g with h|h
  · rw [hf _ h,hp _ h]
  · rw [ho _ h,map_neg,hq _ h,neg_neg]

end Orthogonal

end BMSZ.Theory
