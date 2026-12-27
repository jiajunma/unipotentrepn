import CombUnipotent.Analysis.IntegralCompareBounds

/-! # The quotient by the previous comparison layer -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}
variable (ha : F.act = G.act) (k : ℤ)

def prior : Submodule (Poly V) (F.compare G ha k) :=
  (F.compare G ha (k-1)).comap (F.compare G ha k).subtype

theorem compare_le : F.compare G ha (k-1) ≤ F.compare G ha k :=
  compare_mono ha (by omega)

def partner (x : F.compare G ha k) : G.compare F ha.symm (-k) :=
  let h := (mem_compare ha).mp x.prop
  ⟨h.choose, (mem_compare ha.symm).mpr ⟨x.val,h.choose_spec.swap⟩⟩

theorem partner_related (x : F.compare G ha k) :
    F.Related G k x.val (partner ha k x).val :=
  ((mem_compare ha).mp x.prop).choose_spec

theorem partner_eq (x : F.compare G ha k) (y : G.compare F ha.symm (-k))
    (h : F.Related G k x.val y.val) :
    (prior ha.symm (-k)).mkQ (partner ha k x) = (prior ha.symm (-k)).mkQ y := by
  apply (Submodule.Quotient.eq _).mpr
  change (partner ha k x).val - y.val ∈ G.compare F ha.symm (-k-1)
  have hz := (partner_related ha k x).sub h
  rw [sub_self] at hz
  exact (related_cokernel ha).mp hz

/-- Pass from one comparison filtration to the corresponding opposite layer. -/
def opposite : F.compare G ha k →ₗ[Poly V]
    ((G.compare F ha.symm (-k)) ⧸ prior ha.symm (-k)) where
  toFun x := (prior ha.symm (-k)).mkQ (partner ha k x)
  map_add' x y := by
    rw [← map_add]
    exact partner_eq ha k _ _ ((partner_related ha k x).add (partner_related ha k y))
  map_smul' p x := by
    rw [RingHom.id_apply,← map_smul]
    exact partner_eq ha k _ _ ((partner_related ha k x).poly ha p)

theorem opposite_eq (x : F.compare G ha k) (y : G.compare F ha.symm (-k))
    (h : F.Related G k x.val y.val) :
    opposite ha k x = (prior ha.symm (-k)).mkQ y :=
  partner_eq ha k x y h

end BMSZ.Analysis.SectionTen.Moment.Layers
