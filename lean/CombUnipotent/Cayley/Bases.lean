import CombUnipotent.Cayley.Rotated
import CombUnipotent.Cayley.Isometry

/-! # The same intertwining condition in both sl₂ bases -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

attribute [local instance 100] LieRing.ofAssociativeRing

def basic : Frame C where
  H := t.H
  E := t.E
  F := t.F
  ef := LinearMap.congr_fun t.ef
  he := LinearMap.congr_fun t.he
  hf := LinearMap.congr_fun t.hf
  h := t.h.skew
  e := t.e.skew
  f := t.f.skew

def rotated : Frame C where
  H := t.hom Sl.Z
  E := t.hom Sl.X
  F := t.hom Sl.Y
  ef := LinearMap.congr_fun (show t.hom Sl.X * t.hom Sl.Y - t.hom Sl.Y * t.hom Sl.X =
    t.hom Sl.Z by rw [← Ring.lie_def,← t.hom.map_lie,Sl.xy])
  he := LinearMap.congr_fun (show t.hom Sl.Z * t.hom Sl.X - t.hom Sl.X * t.hom Sl.Z =
    (2:ℂ) • t.hom Sl.X by rw [← Ring.lie_def,← t.hom.map_lie,Sl.zx,map_smul])
  hf := LinearMap.congr_fun (show t.hom Sl.Z * t.hom Sl.Y - t.hom Sl.Y * t.hom Sl.Z =
    -(2:ℂ) • t.hom Sl.Y by rw [← Ring.lie_def,← t.hom.map_lie,Sl.zy,map_smul])
  h := t.skew _
  e := t.skew _
  f := t.skew _

variable {s t : Normal C} {u : Module.End ℂ V}

def Matches (s t : Normal C) (u : Module.End ℂ V) :=
  ∀ a x, t.hom a (u x) = u (s.hom a x)

theorem matches_iff : Matches s t u ↔ Frame.Links s.basic t.basic u := by
  constructor
  · intro h
    have eqH (r : Normal C) : r.hom Sl.H = r.H := by simp [hom_apply,Sl.H,act_mat]
    have eqE (r : Normal C) : r.hom Sl.E = r.E := by simp [hom_apply,Sl.E,act_mat]
    have eqF (r : Normal C) : r.hom Sl.F = r.F := by simp [hom_apply,Sl.F,act_mat]
    exact ⟨delta_zero.mpr (by simpa only [eqH] using! h Sl.H),
      delta_zero.mpr (by simpa only [eqE] using! h Sl.E),
      delta_zero.mpr (by simpa only [eqF] using! h Sl.F)⟩
  · intro h a x
    have h₁ : ∀ v, t.H (u v) = u (s.H v) := delta_zero.mp h.h
    have h₂ : ∀ v, t.E (u v) = u (s.E v) := delta_zero.mp h.e
    have h₃ : ∀ v, t.F (u v) = u (s.F v) := delta_zero.mp h.f
    simp only [hom_apply,action,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,h₁,h₂,h₃]

theorem rotated_iff : Matches s t u ↔ Frame.Links s.rotated t.rotated u := by
  refine ⟨fun h ↦ ⟨delta_zero.mpr (h _),delta_zero.mpr (h _),delta_zero.mpr (h _)⟩,?_⟩
  intro h a x
  have h₁ : ∀ v, t.hom Sl.Z (u v) = u (s.hom Sl.Z v) := delta_zero.mp h.h
  have h₂ : ∀ v, t.hom Sl.X (u v) = u (s.hom Sl.X v) := delta_zero.mp h.e
  have h₃ : ∀ v, t.hom Sl.Y (u v) = u (s.hom Sl.Y v) := delta_zero.mp h.f
  rw [← Sl.entries a,Sl.coordinates]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h₁,h₂,h₃]

end Normal

end BMSZ.Cayley
