import CombUnipotent.Theory.SiegelSeedNative

/-! # A test for preserving both halves of the plane -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

def Keeps (X : Submodule ℂ V) (g : C.realGroup) := ∀ x ∈ X, g.val x ∈ X

theorem Keeps.mul {X : Submodule ℂ V} {a b : C.realGroup}
    (ha : Keeps X a) (hb : Keeps X b) : Keeps X (a*b) := fun x hx ↦ ha _ (hb x hx)

theorem Keeps.inv [FiniteDimensional ℂ V] {X : Submodule ℂ V} {a : C.realGroup}
    (ha : Keeps X a) : Keeps X a⁻¹ := by
  have he : X.map a.val.toLinearMap = X :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr fun x ↦ ha x)
      (a.val.finrank_map_eq X)
  intro v hv
  obtain ⟨x,hx,hxv⟩ := (show v ∈ X.map a.val.toLinearMap from he.symm ▸ hv)
  change a.val.symm v ∈ X
  rw [← hxv,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
  exact hx

namespace Frame
variable (D : Frame C)

def Levi (g : C.realGroup) := Keeps D.X g ∧ Keeps D.Y g

theorem compact_levi {g : C.realGroup} (hg : Keeps D.X g) (hc : g.val ∈ C.compactGroup) :
    D.Levi g := by
  refine ⟨hg,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← hc.2]
  exact D.LX (hg x hx)

theorem commute {g : C.realGroup} (hg : D.Levi g) (v : V) :
    D.proj (g.val v) = g.val (D.proj v) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := D.decompose v
  rw [map_add,map_add,D.proj_X (hg.1 _ hx),D.proj_Y (hg.2 _ hy),add_zero,
    map_add,D.proj_X hx,D.proj_Y hy,add_zero]

theorem of_commute {g : C.realGroup} (hg : ∀ v, D.proj (g.val v) = g.val (D.proj v)) :
    D.Levi g := by
  constructor
  · intro x hx
    apply D.split_X
    rw [hg,D.proj_X hx]
  · intro y hy
    apply D.split_Y
    rw [hg,D.proj_Y hy,map_zero]

end Frame

end BMSZ.Theory.SiegelSeed
