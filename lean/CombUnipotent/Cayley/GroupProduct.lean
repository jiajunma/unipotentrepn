import CombUnipotent.Cayley.IsometricAction

/-! # The product of the row groups in Construction §9.3 -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}

/-- Centralizer of the entire compatible homomorphism in the complexified K. -/
def group (t : Normal C) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | g ∈ C.complexK ∧ Respects t t g}
  one_mem' := ⟨C.complexK.one_mem,fun _ _ ↦ rfl⟩
  mul_mem' {g h} hg hh :=
    ⟨C.complexK.mul_mem hg.1 hh.1,fun a x ↦ (hg.2 a (h x)).trans (congrArg g (hh.2 a x))⟩
  inv_mem' hg := ⟨C.complexK.inv_mem hg.1,hg.2.symm⟩

theorem member (a : group t) : a.val ∈ C.complexK ∧ Respects t t a.val := a.prop

def action (a : group t) : Family t := (member a).2.push

theorem acts (a : group t) : Acts a.val (action a) := fun _ _ _ ↦ rfl

variable [FiniteDimensional ℂ V] {s : Analysis.Kind} (hs : RowType C s 0)

abbrev Product (t : Normal C) (hs : RowType C s 0) :=
  ∀ n : ℕ, (row t hs n).complexK

def restrict (t : Normal C) (hs : RowType C s 0) : group t →* Product t hs where
  toFun a n := ⟨action a n,((acts a).complexK hs).mp (member a).1 n⟩
  map_one' := by
    funext n
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun f ↦ Subtype.ext rfl
  map_mul' a b := by
    funext n
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun f ↦ Subtype.ext rfl

theorem restrict_apply (a : group t) (n : ℕ) (f : Mult t n) (u : Std n) :
    (((restrict t hs a n).val f).val u) = a.val (f.val u) := rfl

theorem injective : Function.Injective (restrict t hs) := by
  intro a b he
  have h : action a = action b :=
    funext fun n ↦ congrArg Subtype.val (congrFun he n)
  exact Subtype.ext ((acts a).unique hs (h.symm ▸ acts b))

theorem surjective : Function.Surjective (restrict t hs) := by
  intro g
  let q : Family t := fun n ↦ (g n).val
  obtain ⟨a,ha⟩ := acts_surjective hs q
  have hk := (ha.complexK hs).mpr (fun n ↦ (g n).prop)
  refine ⟨⟨a,hk,ha.intertwines hs⟩,?_⟩
  funext n
  apply Subtype.ext
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  exact LinearMap.ext fun u ↦ ha n f u

/-- The product is over all positive lengths, including the trivial factors. -/
def decomposition (t : Normal C) (hs : RowType C s 0) : group t ≃* Product t hs :=
  MulEquiv.ofBijective (restrict t hs) ⟨injective hs,surjective hs⟩

theorem component (a : group t) (n : ℕ) (f : Mult t n) (u : Std n) :
    ((decomposition t hs a n).val f).val u = a.val (f.val u) := rfl

end Levi

end BMSZ.Cayley
