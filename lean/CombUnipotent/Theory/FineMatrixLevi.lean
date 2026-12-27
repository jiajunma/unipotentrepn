import CombUnipotent.Theory.FineMatrixFrame

/-! # Stabilizer of the isotropic flag and its compact Levi projection -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
namespace Model
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)

/-- The actual action on the isotropic flag, written in the real GL coordinates. -/
def Restricts (g : G) (q : standard b ℝ) : Prop :=
  ∀ x, (D.act g).val (F.inl x) = F.inl (toCoord e q.val.val *ᵥ x)

theorem restricts_mul {g h : G} {q r : standard b ℝ}
    (hg : D.Restricts F e g q) (hh : D.Restricts F e h r) :
    D.Restricts F e (g*h) (q*r) := by
  intro x
  rw [map_mul]
  change (D.act g).val ((D.act h).val (F.inl x)) =
      F.inl (toCoord e (q.val.val * r.val.val) *ᵥ x)
  rw [hh,hg,map_mul,Matrix.mulVec_mulVec]

theorem matrix_eq {g : G} {q : standard b ℝ} (h : D.Restricts F e g q) :
    D.matrix F g = toCoord e q.val.val := by
  apply Matrix.mulVec_injective
  funext x
  rw [D.matrix_apply,h,F.section_]

/-- Preimage of the standard real block parabolic under restriction to
the maximal isotropic space. The covering kernel is retained. -/
def parabolic : Subgroup G where
  carrier := {g | ∃ q, D.Restricts F e g q}
  one_mem' := by
    refine ⟨1,fun x ↦ ?_⟩
    rw [map_one]
    change F.inl x = F.inl (toCoord e 1 *ᵥ x)
    rw [map_one,Matrix.one_mulVec]
  mul_mem' := by
    rintro g h ⟨q,hq⟩ ⟨r,hr⟩
    exact ⟨q*r,D.restricts_mul F e hq hr⟩
  inv_mem' := by
    rintro g ⟨q,hq⟩
    refine ⟨q⁻¹,fun x ↦ ?_⟩
    rw [map_inv]
    apply (D.act g).val.injective
    change (D.act g).val ((D.act g).val.symm (F.inl x)) =
      (D.act g).val (F.inl (toCoord e q.val.inv *ᵥ x))
    rw [LinearEquiv.apply_symm_apply,hq,Matrix.mulVec_mulVec,← map_mul,
      q.val.val_inv,map_one,Matrix.one_mulVec]

theorem unique {g : G} {q r : standard b ℝ}
    (hq : D.Restricts F e g q) (hr : D.Restricts F e g r) : q = r :=
  Subtype.ext (Units.ext (toCoord_injective e
    ((D.matrix_eq F e hq).symm.trans (D.matrix_eq F e hr))))

/-- The restriction homomorphism, before taking block diagonals. -/
def levi : D.parabolic F e →* standard b ℝ where
  toFun g := Classical.choose g.property
  map_one' := by
    refine D.unique F e (Classical.choose_spec (1 : D.parabolic F e).property) ?_
    intro x
    change (D.act 1).val (F.inl x) = F.inl (toCoord e 1 *ᵥ x)
    rw [map_one,map_one,Matrix.one_mulVec]
    rfl
  map_mul' g h :=
    D.unique F e (Classical.choose_spec (g*h).property)
      (D.restricts_mul F e (Classical.choose_spec g.property) (Classical.choose_spec h.property))

theorem levi_restricts (g : D.parabolic F e) : D.Restricts F e g (D.levi F e g) :=
  Classical.choose_spec g.property

/-- Restriction to the actual intersection with the maximal compact subgroup. -/
def compactLevi := (D.levi F e).comp (FineSections.toParabolic _ D.compact)

theorem compactLevi_orth (h : (D.parabolic F e).comap D.compact.subtype) :
    FineExterior.Orth (D.compactLevi F e h) := by
  have hk := (C.mem_compactGroup (a := (D.act h.val).val)).mp h.val.property
  have hq : D.Restricts F e h.val.val (D.compactLevi F e h) :=
    D.levi_restricts F e (FineSections.toParabolic _ _ h)
  obtain ⟨c,hc,hf⟩ := F.metric
  apply orth_of_metric e
  intro x y
  have hxy := hk.2 (F.inl x) (F.inl y)
  rw [hq,hq,hf,hf] at hxy
  exact mul_left_cancel₀ hc hxy

theorem compactLevi_onto (q : standard b ℝ) (hq : FineExterior.Orth q) :
    ∃ h, D.compactLevi F e h = q := by
  obtain ⟨k,hk⟩ := D.diagonal F _ (orth_reindex e hq)
  have hr : D.Restricts F e k q := hk
  let h : (D.parabolic F e).comap D.compact.subtype := ⟨k,q,hr⟩
  exact ⟨h,D.unique F e (D.levi_restricts F e (FineSections.toParabolic _ _ h)) hr⟩

/-- The compact Levi hypotheses for the exterior-power computation are
consequences of the flag coordinates. -/
def projection : FineExterior.Projection e ((D.parabolic F e).comap D.compact.subtype).subtype
    (D.rho F) where
  q := D.compactLevi F e
  orth := D.compactLevi_orth F e
  onto := D.compactLevi_onto F e
  matrix h := D.matrix_eq F e (D.levi_restricts F e (FineSections.toParabolic _ _ h))

end Model

end BMSZ.Theory.FineMatrix
