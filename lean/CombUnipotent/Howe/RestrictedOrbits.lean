import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible

/-!
# The algebraic restricted dual

Take the finite orbit span for the entire algebraic compact cover.
On every finite-dimensional subspace of this dual, all linear
functionals are given by evaluation on the original module.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}

theorem finite_evaluations [FiniteDimensional ℂ U] (B : U →ₗ[ℂ] Dual ℂ X)
    (hb : Function.Injective B) : Function.Surjective B.flip := by
  apply LinearMap.dualMap_injective_iff.mp
  intro f g h
  obtain ⟨u,rfl⟩ := (Module.evalEquiv ℂ U).surjective f
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ U).surjective g
  exact congrArg (Module.evalEquiv ℂ U) (hb h)

def transposeAction (r : G →* End ℂ X) : G →* End ℂ (Dual ℂ X) where
  toFun g := (r g⁻¹).dualMap
  map_one' := by rw [inv_one,map_one]; rfl
  map_mul' a b := by rw [mul_inv_rev,map_mul]; rfl

namespace HC
variable (M : HC s X)

def restricted : Submodule ℂ (Dual ℂ X) where
  carrier := {l | FiniteDimensional ℂ (HarishChandra.orbit (transposeAction M.K) l)}
  zero_mem' := by
    apply Submodule.finiteDimensional_of_le (S₂ := ⊥)
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    simp
  add_mem' := by
    intro l m hl hm
    let r := transposeAction M.K
    have : FiniteDimensional ℂ (HarishChandra.orbit r l) := hl
    have : FiniteDimensional ℂ (HarishChandra.orbit r m) := hm
    apply Submodule.finiteDimensional_of_le
      (S₂ := HarishChandra.orbit r l ⊔ HarishChandra.orbit r m)
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    dsimp only
    rw [map_add]
    exact Submodule.add_mem_sup (mem_orbit r g l) (mem_orbit r g m)
  smul_mem' := by
    intro c l hl
    let r := transposeAction M.K
    have : FiniteDimensional ℂ (HarishChandra.orbit r l) := hl
    apply Submodule.finiteDimensional_of_le (S₂ := HarishChandra.orbit r l)
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    dsimp only
    rw [map_smul]
    exact Submodule.smul_mem _ c (mem_orbit r g l)

theorem in_restricted {S : Submodule ℂ (Dual ℂ X)} [FiniteDimensional ℂ S]
    {l : Dual ℂ X} (h : ∀ g, transposeAction M.K g l ∈ S) : l ∈ M.restricted := by
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact h g

theorem restricted_stable (g : G) (l : Dual ℂ X) (hl : l ∈ M.restricted) :
    transposeAction M.K g l ∈ M.restricted := by
  let r := transposeAction M.K
  have : FiniteDimensional ℂ (HarishChandra.orbit r l) := hl
  exact M.in_restricted (S := HarishChandra.orbit r l) fun k ↦ orbit_stable r l k _ (mem_orbit r g l)

def restrictedK : G →* End ℂ M.restricted :=
  restrictAction (transposeAction M.K) M.restricted M.restricted_stable

theorem restrictedK_apply (g : G) (l : M.restricted) (x : X) :
    (M.restrictedK g l).val x = l.val (M.K g⁻¹ x) := rfl

theorem restrictedK_finite (l : M.restricted) :
    FiniteDimensional ℂ (HarishChandra.orbit M.restrictedK l) := by
  let S := HarishChandra.orbit M.restrictedK l
  let T := HarishChandra.orbit (transposeAction M.K) l.val
  have : FiniteDimensional ℂ T := l.prop
  have h : S ≤ T.comap M.restricted.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact mem_orbit (transposeAction M.K) g l.val
  exact FiniteDimensional.of_injective
    ((M.restricted.subtype.comp S.subtype).codRestrict T fun x ↦ h x.prop)
    (by
      intro x y e
      have eq : x.val.val = y.val.val := congrArg (fun z : T ↦ z.val) e
      exact Subtype.ext (Subtype.ext eq))

end HC
end BMSZ.AC
