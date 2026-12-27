import CombUnipotent.Analysis.IntegralThetaLift

/-! # Image filtration on an arbitrary quotient of commutative theta -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {G H : Type*}
  {A M N : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

namespace Image

variable (p : A ⊗[R] M →ₗ[S] N) (I : Ideal R) (n : ℕ)

def restrict : A ⊗[R] (power M I n) →ₗ[S] N where
  toFun z := p (((power M I n).subtype.lTensor A) z)
  map_add' x y := by rw [map_add,map_add]
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add,map_add,hx,hy,RingHom.id_apply]
    | tmul x y =>
      rw [smul_tmul',LinearMap.lTensor_tmul,← smul_tmul',map_smul,LinearMap.lTensor_tmul]
      rfl

@[simp] theorem restrict_tmul (x : A) (y : power M I n) :
    restrict p I n (x ⊗ₜ[R] y) = p (x ⊗ₜ[R] y.val) := rfl

def part := (restrict p I n).range

def image := (restrict p I n).rangeRestrict

theorem mem (x : A) (y : M) (hy : y ∈ power M I n) :
    p (x ⊗ₜ[R] y) ∈ part p I n := ⟨x ⊗ₜ[R] ⟨y,hy⟩,rfl⟩

theorem start (ho : Function.Surjective p) : part p I 0 = ⊤ := by
  refine eq_top_iff.mpr fun z hz ↦ ?_
  clear hz
  obtain ⟨t,rfl⟩ := ho z
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact mem p I 0 x y (by rw [power_zero]; trivial)
  | add x y hx hy => rw [map_add]; exact (part p I 0).add_mem hx hy

theorem finish (he : power M I n = ⊥) : part p I n = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨t,rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have : y.val = 0 := he.le y.prop
    rw [restrict_tmul,this,tmul_zero,map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem step : part p I (n+1) ≤ part p I n := by
  rintro _ ⟨t,rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact mem p I n x y.val (power_le M I n y.prop)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- The denominator in the image subquotient. -/
def lower := (part p I (n+1)).comap (part p I n).subtype
abbrev Piece := part p I n ⧸ lower p I n

def toPiece : A ⊗[R] (power M I n) →ₗ[S] Piece p I n :=
  (lower p I n).mkQ.comp (image p I n)

theorem toPiece_onto : Function.Surjective (toPiece p I n) :=
  (lower p I n).mkQ_surjective.comp (by
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩)

theorem toPiece_zero (x : A) (y : power M I n) (hy : y ∈ multiple (power M I n) I) :
    toPiece p I n (x ⊗ₜ[R] y) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (mem p I (n+1) x _ ((multiple_mem M I n y).mp hy))

theorem stable {t : H → N →+ N} (b : H → A → A)
    (he : ∀ h x y, t h (p (x ⊗ₜ[R] y)) = p (b h x ⊗ₜ[R] y)) :
    Stable t (part p I n) := by
  rintro h _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [restrict_tmul,he]; exact mem p I n _ _ y.prop
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy

end Image

end BMSZ.Analysis.SectionTen.Moment
