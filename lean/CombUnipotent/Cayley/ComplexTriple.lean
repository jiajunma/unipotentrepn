import CombUnipotent.Cayley.Orbits
import CombUnipotent.Cayley.Isotypic
import CombUnipotent.Orbit.ImaginaryOrbits
import CombUnipotent.Orbit.ComplexExistence
import CombUnipotent.Orbit.NilpotentOrbit

/-! # Complex triples for the full isometry group in (9.3) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace JM
open Analysis
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} {xs : DualPart}

/-- The target condition in (9.3) only refers to the complex bilinear form. -/
def Skew (C : ClassicalSpace V) (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∀ a, ρ a ∈ C.g

theorem ef (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ρ Sl.E * ρ Sl.F - ρ Sl.F * ρ Sl.E = ρ Sl.H := by
  rw [← Ring.lie_def,← ρ.map_lie,Sl.ef]

theorem he (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ρ Sl.H * ρ Sl.E - ρ Sl.E * ρ Sl.H = (2 : ℂ) • ρ Sl.E := by
  rw [← Ring.lie_def,← ρ.map_lie,Sl.he,map_smul]

theorem hf (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ρ Sl.H * ρ Sl.F - ρ Sl.F * ρ Sl.H = -(2 : ℂ) • ρ Sl.F := by
  rw [← Ring.lie_def,← ρ.map_lie,Sl.hf,map_smul]

def Skew.frame (h : Skew C ρ) : Frame C where
  H := ρ Sl.H
  E := ρ Sl.E
  F := ρ Sl.F
  ef := LinearMap.congr_fun (ef ρ)
  he := LinearMap.congr_fun (he ρ)
  hf := LinearMap.congr_fun (hf ρ)
  h := h _
  e := h _
  f := h _

theorem act_X (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ρ Sl.X = odd (ρ Sl.H) (ρ Sl.E) (ρ Sl.F) := by
  rw [Sl.X,Sl.expansion,map_add,map_add,map_smul,map_smul,map_smul,one_smul]
  rfl

theorem act_e (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ρ Sl.e = I • ρ Sl.E := by
  simp [Sl.e,Sl.expansion]

variable [FiniteDimensional ℂ V]

theorem raising (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) : IsNilpotent (ρ Sl.E) :=
  weight_nilpotent (he ρ) (by norm_num)

theorem lowering (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) : IsNilpotent (ρ Sl.F) :=
  weight_nilpotent (hf ρ) (by norm_num)

omit [FiniteDimensional ℂ V] in
theorem columns_e : HasColumns (ρ Sl.e) xs ↔ HasColumns (ρ Sl.E) xs := by
  rw [act_e,columns_smul I_ne_zero]

theorem move (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (change (ρ Sl.F) (lowering ρ)).conj (ρ Sl.e) = ρ Sl.X := by
  rw [act_e,act_X]
  exact change_conj (ef ρ) (hf ρ) (lowering ρ)

theorem columns_X : HasColumns (ρ Sl.X) xs ↔ HasColumns (ρ Sl.E) xs := by
  rw [← move,← columns_e]
  constructor
  · intro h
    have he := h.conj (change (ρ Sl.F) (lowering ρ)).symm
    simpa using he
  exact fun h ↦ h.conj _

theorem Skew.orbit (h : Skew C ρ) : ρ Sl.X ∈ KS.orbit C.isometryGroup (ρ Sl.e) := by
  obtain ⟨k,hk⟩ := raising ρ
  have hc := nilpotent_columns hk
  obtain ⟨f,hf,ha⟩ := (nilpotent_isometry rfl (h Sl.e) (h Sl.X) (columns_e.mpr hc)).mpr
    (columns_X.mpr hc)
  exact ⟨f,hf,KS.conj_eq.mpr ha⟩

end JM

end BMSZ.Cayley
