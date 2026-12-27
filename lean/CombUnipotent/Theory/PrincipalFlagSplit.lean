import CombUnipotent.Theory.PrincipalFlagModels

/-! # Unique Cartan times kernel factorization -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {P H : Type} [Group P] [Group H]

/-- A retraction onto the given Cartan. -/
structure Projection (ι : H →* P) where
  torus : P →* H
  restricts : ∀ a, torus (ι a) = a

namespace Projection
variable {ι : H →* P} (p : Projection ι)

def kernel := p.torus.ker

def remove (g : P) : p.kernel :=
  ⟨(ι (p.torus g))⁻¹ * g,by
    change p.torus _ = 1
    rw [map_mul,map_inv,p.restricts,inv_mul_cancel]⟩

def decompose : H × p.kernel ≃ P where
  toFun t := ι t.1 * t.2.val
  invFun g := (p.torus g,p.remove g)
  left_inv t := by
    have ht : p.torus (ι t.1 * t.2.val) = t.1 := by
      rw [map_mul,p.restricts,show p.torus t.2.val = 1 from t.2.property,mul_one]
    refine Prod.ext ht (Subtype.ext ?_)
    change (ι (p.torus _))⁻¹ * _ = _
    rw [ht,inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left _ _

theorem unique (x y : H) (u v : p.kernel) :
    ι x * u.val = ι y * v.val ↔ x = y ∧ u = v := by
  change p.decompose (x,u) = p.decompose (y,v) ↔ _
  rw [p.decompose.injective.eq_iff,Prod.mk.injEq]

theorem inflated (χ : P →* ℂ) :
    (∀ u : p.kernel, χ u.val = 1) ↔ (χ.comp ι).comp p.torus = χ := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    have he : ι (p.torus g) * (p.remove g).val = g := p.decompose.apply_symm_apply g
    have hh := congrArg χ he
    rw [map_mul,h,mul_one] at hh
    exact hh
  intro h u
  have he := DFunLike.congr_fun h u.val
  rw [MonoidHom.comp_apply,show p.torus u.val = 1 from u.property,map_one] at he
  exact he.symm

end Projection

end BMSZ.Theory.PrincipalFlag
