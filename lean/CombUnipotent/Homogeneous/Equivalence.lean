import CombUnipotent.Homogeneous.ClassMap

/-! # The ordered Grothendieck group of polynomial descent data -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

variable (U r)

def evaluate : Assignment (descent U r) (Stabilizer.bundles U r) where
  onObj := Datum.fibre
  exact := Datum.exact_iff.mp
  base _ := rfl
  rank _ := rfl

def associate : Assignment (Stabilizer.bundles U r) (descent U r) where
  onObj := associated
  exact := by
    intro A B C h
    apply Datum.exact_iff.mpr
    rw [fibre_associated A,fibre_associated B,fibre_associated C]
    exact h
  base _ := rfl
  rank _ := rfl

variable {U r}

theorem class_of_fibre (A B : Datum U r) (he : A.fibre = B.fibre) :
    (descent U r).bundle A = (descent U r).bundle B := by
  let Z : Stabilizer.Entry U r :=
    ⟨A.base,0,1,fun x ↦ ⟨_,Expression.constant x,fun _ ↦ rfl⟩⟩
  have h : Stabilizer.Exact A.fibre A.fibre Z := by
    refine ⟨rfl,rfl,⟨LinearMap.id,0,Function.injective_id,
      fun y ↦ ⟨0,Subsingleton.elim _ _⟩,?_,fun _ _ ↦ rfl,fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    rw [range_id,ker_zero]
  have h₁ : Datum.Exact A A (associated Z) := Datum.exact_iff.mpr (by rwa [fibre_associated])
  have h₂ : Datum.Exact B A (associated Z) := Datum.exact_iff.mpr (by rwa [← he,fibre_associated])
  exact add_right_cancel (((descent U r).bundle_add (i := A) (j := A) (k := associated Z)
    h₁).symm.trans ((descent U r).bundle_add (i := B) (j := A) (k := associated Z) h₂))

variable (U r)

theorem eval_assoc : (evaluate U r).onK.comp (associate U r).onK = LinearMap.id := by
  apply class_ext
  intro A
  rw [comp_apply,Assignment.on_bundle,Assignment.on_bundle]
  exact congrArg (Stabilizer.bundles U r).bundle (fibre_associated A)

theorem assoc_eval : (associate U r).onK.comp (evaluate U r).onK = LinearMap.id := by
  apply class_ext
  intro A
  rw [comp_apply,Assignment.on_bundle,Assignment.on_bundle]
  exact class_of_fibre _ _ (fibre_associated _)

def linearEquiv : (descent U r).K ≃ₗ[ℤ] (Stabilizer.bundles U r).K :=
  LinearEquiv.ofLinearMap (evaluate U r).onK (associate U r).onK (eval_assoc U r) (assoc_eval U r)

def orderedEquiv : (descent U r).K ≃+o (Stabilizer.bundles U r).K where
  __ := (linearEquiv U r).toAddEquiv
  map_le_map_iff' := by
    intro x y
    refine ⟨fun h ↦ ?_,fun h ↦ (evaluate U r).monotone h⟩
    have hh := (associate U r).monotone (a := (evaluate U r).onK x) (b := (evaluate U r).onK y) h
    change ((associate U r).onK.comp (evaluate U r).onK) x ≤
      ((associate U r).onK.comp (evaluate U r).onK) y at hh
    rwa [assoc_eval] at hh

theorem ordered_bundle (A : Datum U r) :
    orderedEquiv U r ((descent U r).bundle A) = (Stabilizer.bundles U r).bundle A.fibre :=
  (evaluate U r).on_bundle A

theorem weak (x : (descent U r).K) :
    (Stabilizer.bundles U r).weak (orderedEquiv U r x) = (descent U r).weak x :=
  LinearMap.congr_fun (evaluate U r).weak x

theorem effective_iff (x : (descent U r).K) :
    orderedEquiv U r x ∈ (Stabilizer.bundles U r).effective ↔ x ∈ (descent U r).effective := by
  rw [← Fibres.nonneg,← Fibres.nonneg,← map_zero (orderedEquiv U r),map_le_map_iff]

end BMSZ.Homogeneous
