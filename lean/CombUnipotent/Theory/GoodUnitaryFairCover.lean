import CombUnipotent.Theory.GoodUnitaryFairDiagonal

/-! # The Levi in the genuine determinant cover -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant.Signature

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

/-- Pull back the actual group cover along the ordinary block embedding. -/
def lifted (cv : Bool) : Subgroup (B.Levi × group (cv,pq)) where
  carrier := {x | B.includeLevi x.1 = Opposition.forget (cv,pq) x.2}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change B.includeLevi (x.1 * y.1) = Opposition.forget _ (x.2 * y.2)
    change B.includeLevi x.1 = Opposition.forget (cv,pq) x.2 at hx
    change B.includeLevi y.1 = Opposition.forget (cv,pq) y.2 at hy
    rw [map_mul,hx,hy,map_mul]
  inv_mem' := by
    intro x hx
    change B.includeLevi x.1⁻¹ = Opposition.forget _ x.2⁻¹
    change B.includeLevi x.1 = Opposition.forget (cv,pq) x.2 at hx
    rw [map_inv,hx,map_inv]

variable {cv : Bool}

def ordinary (cv : Bool) : B.lifted cv →* B.Levi :=
  (MonoidHom.fst _ _).comp (B.lifted cv).subtype

def ambient (cv : Bool) : B.lifted cv →* group (cv,pq) :=
  (MonoidHom.snd _ _).comp (B.lifted cv).subtype

theorem ordinary_onto (cv : Bool) : Function.Surjective (B.ordinary cv) := by
  intro x
  obtain ⟨y,hy⟩ := Opposition.forget_onto (cv,pq) (B.includeLevi x)
  exact ⟨⟨(x,y),hy.symm⟩,rfl⟩

theorem ambient_injective (cv : Bool) : Function.Injective (B.ambient cv) := by
  intro x y h
  refine Subtype.ext (Prod.ext (B.include_injective ?_) h)
  exact x.property.trans ((congrArg (Opposition.forget _) h).trans y.property.symm)

theorem ambient_matrix (x : B.lifted cv) :
    projection (cv,pq) (B.ambient cv x) = B.matrix (B.ordinary cv x) :=
  congrArg (projection (Full pq)) x.property.symm

def phase (cv : Bool) : B.lifted cv →* ℂ :=
  (scalar (cv,pq)).comp (B.ambient cv)

theorem phase_unit (x : B.lifted cv) : Complex.normSq (B.phase cv x) = 1 := by
  have h := Opposition.scalar_unit (B.ambient cv x)
  rw [Complex.mul_conj,← Complex.ofReal_one,Complex.ofReal_inj] at h
  exact h

theorem phase_square (x : B.lifted cv) :
    B.phase cv x ^ 2 = (B.determinant (B.ordinary cv x) : ℂ) ^ cv.toNat := by
  have h := phase_eq (B.ambient cv x)
  unfold Phase at h
  rw [B.ambient_matrix,B.matrix_det] at h
  change scalar (cv,pq) (B.ambient cv x) ^ 2 = _
  cases cv <;> simp at h ⊢ <;> simp [h]

def inducing (cv : Bool) (l : B.Index → ℤ) : B.lifted cv →* ℂ :=
  B.phase cv * ((Units.coeHom ℂ).comp ((B.character l).comp (B.ordinary cv)))

theorem inducing_apply (l : B.Index → ℤ) (x : B.lifted cv) :
    B.inducing cv l x = B.phase cv x * (B.character l (B.ordinary cv x) : ℂ) := rfl

theorem inducing_unit (l : B.Index → ℤ) (x : B.lifted cv) :
    Complex.normSq (B.inducing cv l x) = 1 := by
  rw [B.inducing_apply,map_mul,B.phase_unit,B.character_unit,one_mul]

theorem inducing_kernel (l : B.Index → ℤ) (x : B.lifted cv) (h : B.ordinary cv x = 1) :
    B.inducing cv l x = scalar (cv,pq) (B.ambient cv x) := by
  rw [B.inducing_apply,h,map_one,Units.val_one,mul_one]
  rfl

theorem inducing_line (cv : Bool) (l : B.Index → ℤ) :
    UnitaryLift.Unitarizable (GLUnitary.line (B.inducing cv l)) :=
  GLUnitary.line_unitary (B.inducing_unit l)

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
