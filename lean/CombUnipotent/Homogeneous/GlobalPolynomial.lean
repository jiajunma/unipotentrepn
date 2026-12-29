import CombUnipotent.Homogeneous.RegularOperations

/-! # Locally regular functions on an affine set are polynomial -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]

variable {A : CoordAlg K X} {B : CoordAlg K Y} {C : CoordAlg K Z}
variable {f g : X → K} {x : X}

/-- Denominators whose products with the given function belong to the
coordinate ring. -/
def denominatorIdeal (A : CoordAlg K X) (f : X → K) : Ideal A where
  carrier := {q | ∃ p : A, ∀ x, p.val x = q.val x * f x}
  zero_mem' := ⟨0,fun x ↦ (zero_mul (f x)).symm⟩
  add_mem' := by
    rintro q s ⟨p,hp⟩ ⟨r,hr⟩
    refine ⟨p+r,fun x ↦ ?_⟩
    change p.val x + r.val x = (q.val x + s.val x) * f x
    rw [hp,hr,add_mul]
  smul_mem' := by
    rintro a q ⟨p,hp⟩
    refine ⟨a*p,fun x ↦ ?_⟩
    change a.val x * p.val x = a.val x * q.val x * f x
    rw [hp,mul_assoc]

/-- A proper ideal has a zero in the given set if every character is
realized by evaluation. -/
theorem point_ideal [Algebra.FiniteType K A] [IsAlgClosed K] (ha : AllPoints A)
    (I : Ideal A) (hI : I ≠ ⊤) : ∃ x : X, ∀ q ∈ I, (q : A).val x = 0 := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨ψ⟩ := closed_point (K := K) (B := A ⧸ I) (L := K)
  obtain ⟨x,hx⟩ := ha (ψ.comp (Ideal.Quotient.mkₐ K I))
  refine ⟨x,fun q hq ↦ ?_⟩
  change evalAt A x q = 0
  rw [hx]
  change ψ (Ideal.Quotient.mk I q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq,map_zero]

theorem polynomial_of_regular [Algebra.FiniteType K A] [IsAlgClosed K] (ha : AllPoints A)
    (hf : ∀ x, RegAt A f x) : f ∈ A := by
  have hI : denominatorIdeal A f = ⊤ := by
    by_contra h
    obtain ⟨x,hx⟩ := point_ideal ha _ h
    obtain ⟨p,q,hq,hp⟩ := hf x
    exact hq (hx q ⟨p,hp⟩)
  obtain ⟨p,hp⟩ := (show (1 : A) ∈ denominatorIdeal A f by rw [hI]; trivial)
  have he : p.val = f := funext fun x ↦ (hp x).trans (one_mul _)
  exact he ▸ p.property

end BMSZ.Homogeneous
