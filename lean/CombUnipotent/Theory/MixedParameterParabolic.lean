import CombUnipotent.Theory.MixedParameterFlag

/-! # The preimage of the actual isotropic stabilizer -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {S : Stage}

def stabilizer (S : Stage) (P : Submodule ℂ S.V) : Subgroup S.space.realGroup where
  carrier := {g | ∀ x, g.val x ∈ P ↔ x ∈ P}
  one_mem' := fun _ ↦ Iff.rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h.val x)).trans (hh x)
  inv_mem' := by
    intro g hg x
    have he := (hg (g.val.symm x)).symm
    rw [LinearEquiv.apply_symm_apply] at he
    exact he

def projection (u : Position C S s z) : T.G s z →* S.space.realGroup :=
  S.native.defining.data.rep.comp u.group.symm.toMonoidHom

def parabolic (u : Position C S s z) (P : Submodule ℂ S.V) : Subgroup (T.G s z) :=
  (stabilizer S P).comap (projection u)

theorem mem (u : Position C S s z) (P : Submodule ℂ S.V) (g : T.G s z) :
    g ∈ parabolic u P ↔ ∀ x, (projection u g).val x ∈ P ↔ x ∈ P := Iff.rfl

theorem kernel (u : Position C S s z) (P : Submodule ℂ S.V) :
    (projection u).ker ≤ parabolic u P := by
  intro g hg
  change projection u g ∈ stabilizer S P
  rw [MonoidHom.mem_ker.mp hg]
  exact (stabilizer S P).one_mem

theorem deck (u : Position C S .M z) (P : Submodule ℂ S.V)
    (c : S.toClassicalGroup.CoverData) : MetaplecticLevi.residual u c ∈ parabolic u P :=
  kernel u P (MonoidHom.mem_ker.mpr (MetaplecticLevi.projection_deck u c))

end Flag

end BMSZ.Theory.MixedParameter
