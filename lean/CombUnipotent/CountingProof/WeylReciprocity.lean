import Mathlib.RepresentationTheory.Induced
import Mathlib.Basic.Complex.Basic

/-! # Frobenius reciprocity for induction from a linear character -/

noncomputable section

namespace BMSZ.Counting
open CategoryTheory Representation

variable {G K V : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]

/-- A character on a one dimensional complex vector space. -/
def characterLine (χ : K →* ℂ) : Representation ℂ K ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp χ

def characterSpace (χ : K →* ℂ) (R : Representation ℂ K V) : Submodule ℂ V where
  carrier := {v | ∀ k, R k v = χ k • v}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by intro k; rw [map_add,hx k,hy k,smul_add]
  smul_mem' a x hx := by intro k; rw [map_smul,hx k,smul_comm]

def characterEquiv (χ : K →* ℂ) (R : Representation ℂ K V) :
    (characterLine χ).IntertwiningMap R ≃ₗ[ℂ] characterSpace χ R where
  toFun f := ⟨f 1,by
    intro k
    rw [← IntertwiningMap.isIntertwining (characterLine χ) R f]
    exact map_smul f (χ k) 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v.val,fun k ↦ by
    apply LinearMap.ext_ring
    change (χ k * 1) • v.val = R k ((1:ℂ) • v.val)
    rw [mul_one,one_smul,v.prop k]⟩
  left_inv f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext_ring
    exact one_smul ℂ _
  right_inv v := Subtype.ext (one_smul ℂ _)

/-- The multiplicity space on the actual induced module of mathlib. -/
def frobenius (φ : K →* G) (χ : K →* ℂ) (R : Representation ℂ G V) :
    (Rep.ind φ (Rep.of (characterLine χ)) ⟶ Rep.of R) ≃ₗ[ℂ] characterSpace χ (R.comp φ) :=
  (Rep.indResHomEquiv.{0} φ _ _).trans
    ((Rep.homLinearEquiv _ _).trans (characterEquiv χ (R.comp φ)))

def inducedMultiplicity (φ : K →* G) (χ : K →* ℂ) (R : Representation ℂ G V) :=
  Module.finrank ℂ (Rep.ind φ (Rep.of (characterLine χ)) ⟶ Rep.of R)

theorem inducedMultiplicity_eq (φ : K →* G) (χ : K →* ℂ) (R : Representation ℂ G V) :
    inducedMultiplicity φ χ R = Module.finrank ℂ (characterSpace χ (R.comp φ)) :=
  (frobenius φ χ R).finrank_eq

end BMSZ.Counting
