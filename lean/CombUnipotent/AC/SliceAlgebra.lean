import CombUnipotent.AC.Equivariant
import CombUnipotent.Analysis.IntegralCycleComparison
import CombUnipotent.Analysis.IntegralThetaRegular

/-! # The slice coordinate ring and its conjugation action -/

noncomputable section
namespace BMSZ.AC.Mixed
open Analysis.SectionTen.Moment

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Factorization through the coordinate ring of the vector space
of noncompact directions, with all ambient linear forms as generators. -/
def OnSlice (Q : ClassicalSpace V) (M : Type) [AddCommGroup M] [Module (Poly V) M] : Prop :=
  ∀ p : Poly V, (∀ x ∈ Q.p, ev x p = 0) → p ∈ Module.annihilator (Poly V) M

end BMSZ.AC.Mixed

namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : Type} [AddCommGroup M] [Module ℂ M]

open MvPolynomial

def vanish (Q : ClassicalSpace V) : Ideal (Poly V) where
  carrier := {p | ∀ x ∈ Q.p, ev x p = 0}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := fun {p q} hp hq x hx ↦ by rw [map_add,hp x hx,hq x hx,add_zero]
  smul_mem' := fun a p hp x hx ↦ by rw [smul_eq_mul,map_mul,hp x hx,mul_zero]

abbrev RingOf (Q : ClassicalSpace V) := Poly V ⧸ vanish Q

abbrev restrict (Q : ClassicalSpace V) : Poly V →ₐ[ℂ] RingOf Q :=
  Ideal.Quotient.mkₐ ℂ (vanish Q)

def evaluate (x : Q.p) : RingOf Q →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (vanish Q) (aeval (Infinitesimal.point x.val))
    (fun _ h ↦ h x.val x.prop)

theorem eval_restrict (x : Q.p) (p : Poly V) :
    evaluate x (restrict Q p) = ev x.val p := rfl

theorem point_ext {a b : RingOf Q} (h : ∀ x : Q.p, evaluate x a = evaluate x b) : a = b := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) b
  rw [← sub_eq_zero,← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  rw [map_sub]
  exact sub_eq_zero.mpr (h ⟨x,hx⟩)

def translate (s : Cover G Q) (g : G) : RingOf Q →ₐ[ℂ] RingOf Q :=
  Ideal.Quotient.liftₐ (vanish Q) ((restrict Q).comp (rename (conjugate (s.rep g⁻¹))))
    (by
      intro p hp
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      intro x hx
      change ev x (rename (conjugate (s.rep g⁻¹)) p) = 0
      rw [conjugate_eval]
      exact hp _ (Q.conj_mem_p (s.compact g⁻¹) hx))

theorem translate_apply (s : Cover G Q) (g : G) (a : RingOf Q) (x : Q.p) :
    evaluate x (translate s g a) =
      evaluate ⟨_,Q.conj_mem_p (s.compact g⁻¹) x.prop⟩ a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) a
  exact conjugate_eval _ _ _

def action (s : Cover G Q) : G →* (RingOf Q →ₐ[ℂ] RingOf Q) where
  toFun := translate s
  map_one' := by
    apply AlgHom.ext
    intro a
    apply point_ext
    intro x
    rw [translate_apply]
    apply congrArg (fun y : Q.p ↦ evaluate y a)
    apply Subtype.ext
    change (s.rep ((1 : G)⁻¹)).conj x.val = x.val
    rw [inv_one,map_one]
    rfl
  map_mul' g k := by
    apply AlgHom.ext
    intro a
    apply point_ext
    intro x
    change _ = evaluate x (translate s g (translate s k a))
    rw [translate_apply,translate_apply,translate_apply]
    apply congrArg (fun y : Q.p ↦ evaluate y a)
    apply Subtype.ext
    change (s.rep (g*k)⁻¹).conj x.val = (s.rep k⁻¹).conj ((s.rep g⁻¹).conj x.val)
    rw [mul_inv_rev,map_mul]
    rfl

theorem action_restrict (s : Cover G Q) (g : G) (p : Poly V) :
    action s g (restrict Q p) = restrict Q (rename (conjugate (s.rep g⁻¹)) p) := rfl

end BMSZ.AC.Affine
