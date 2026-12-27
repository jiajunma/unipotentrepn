import CombUnipotent.Theory.OrthogonalMaps

/-! # Averaging over the two components -/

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

theorem other_mul (u : Position C S s z) (f : Map T s z a b) (g k : S.G) :
    other u g (other u k f) = other u (g*k) f := by
  ext x
  simp only [other_apply,mul_inv_rev,act_mul]

theorem other_iff (u : Position C S s z) (f : Map T s z a b) (g : S.G) :
    other u g f = f ↔ ∀ x, f (u.action a g x) = u.action b g (f x) := by
  constructor
  · intro h x
    have he := DFunLike.congr_fun h (u.action a g x)
    rwa [other_apply,← act_mul,inv_mul_cancel,act_one,eq_comm] at he
  · intro h
    ext x
    rw [other_apply,← h,← act_mul,mul_inv_cancel,act_one]

theorem Even.same (hf : Even u f) (g : S.G) (hg : S.det g = S.det r) :
    other u g f = other u r f := by
  have hk : S.det (r⁻¹ * g) = 1 := by rw [mul,inv,hg,FinalTwist.square]
  have he := (other_iff u f _).mpr (hf _ hk)
  rw [← mul_inv_cancel_left r g,← other_mul,he]

theorem Even.average (hf : Even u f) (hr : S.det r = -1) (g : S.G) x :
    (f + other u r f) (u.action a g x) = u.action b g ((f + other u r f) x) := by
  apply (other_iff u _ g).mp
  rw [show other u g (f + other u r f) = other u g f + other u g (other u r f) by
    ext y
    exact map_add (u.action b g) (f (u.action a g⁻¹ y)) (other u r f (u.action a g⁻¹ y)),other_mul]
  rcases sign g with h|h
  · rw [(other_iff u f g).mpr (hf g h),hf.same (r := r) (g*r) (by rw [mul,h,one_mul])]
  · rw [hf.same g (h.trans hr.symm), (other_iff u f (g*r)).mpr (hf _ (by rw [mul,h,hr]; simp)),add_comm]

end Orthogonal

end BMSZ.Theory
