import CombUnipotent.Homogeneous.RegularPull

/-! # Regularity at a point in polynomial coordinates -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]

variable {A : CoordAlg K X} {B : CoordAlg K Y} {C : CoordAlg K Z}
variable {f g : X → K} {x : X}

/-- A regular germ represented on a principal neighbourhood.
The cleared identity is required on the whole set of points. -/
def RegAt (A : CoordAlg K X) (f : X → K) (x : X) : Prop :=
  ∃ p q : A, q.val x ≠ 0 ∧ ∀ t, p.val t = q.val t * f t

theorem regular_iff : RegAt A f x ↔
    ∃ p q : A, q.val x ≠ 0 ∧ ∀ t, q.val t ≠ 0 → f t = p.val t / q.val t := by
  constructor
  · rintro ⟨p,q,hq,h⟩
    exact ⟨p,q,hq,fun t ht ↦ by rw [h,mul_div_cancel_left₀ _ ht]⟩
  · rintro ⟨p,q,hq,h⟩
    refine ⟨q*p,q*q,mul_ne_zero hq hq,fun t ↦ ?_⟩
    change q.val t * p.val t = q.val t * q.val t * f t
    by_cases ht : q.val t = 0
    · simp [ht]
    rw [mul_assoc,h t ht,mul_div_cancel₀ _ ht]

namespace RegAt

theorem polynomial (hf : f ∈ A) (x : X) : RegAt A f x :=
  ⟨⟨f,hf⟩,1,one_ne_zero,fun t ↦ (one_mul (f t)).symm⟩

theorem mono {D : CoordAlg K X} (h : RegAt A f x) (hd : A ≤ D) : RegAt D f x := by
  obtain ⟨p,q,hq,he⟩ := h
  exact ⟨Subalgebra.inclusion hd p,Subalgebra.inclusion hd q,hq,he⟩

theorem pull {u : Y → X} {y : Y} (h : RegAt A f (u y)) (hu : RegularPull B A u) :
    RegAt B (fun t ↦ f (u t)) y := by
  obtain ⟨p,q,hq,he⟩ := h
  exact ⟨⟨_,hu p.property⟩,⟨_,hu q.property⟩,hq,fun t ↦ he (u t)⟩

theorem add (hf : RegAt A f x) (hg : RegAt A g x) : RegAt A (fun t ↦ f t + g t) x := by
  obtain ⟨p,q,hq,h⟩ := hf
  obtain ⟨r,s,hs,k⟩ := hg
  refine ⟨p*s + q*r,q*s,mul_ne_zero hq hs,fun t ↦ ?_⟩
  change p.val t * s.val t + q.val t * r.val t = q.val t * s.val t * (f t + g t)
  rw [h,k,mul_add,mul_right_comm _ (f t),mul_assoc _ _ (g t)]

theorem mul (hf : RegAt A f x) (hg : RegAt A g x) : RegAt A (fun t ↦ f t * g t) x := by
  obtain ⟨p,q,hq,h⟩ := hf
  obtain ⟨r,s,hs,k⟩ := hg
  refine ⟨p*r,q*s,mul_ne_zero hq hs,fun t ↦ ?_⟩
  change p.val t * r.val t = q.val t * s.val t * (f t * g t)
  rw [h,k,mul_mul_mul_comm]

end RegAt

end BMSZ.Homogeneous
