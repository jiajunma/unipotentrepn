import CombUnipotent.Theory.SiegelLiftDual

/-! # The real isotropic plane and its compact perpendicular -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

structure Frame (C : ClassicalSpace V) where
  X : Submodule ℂ V
  hd : C.d = -1
  stable : ∀ x ∈ X, C.J x ∈ X
  null : ∀ x ∈ X, ∀ y ∈ X, C.B x y = 0
  split : IsCompl X (X.map C.L)

namespace Frame
variable (D : Frame C)

abbrev Y := D.X.map C.L

theorem LX {x : V} (hx : x ∈ D.X) : C.L x ∈ D.Y := Submodule.mem_map_of_mem hx

theorem LY {x : V} (hx : x ∈ D.Y) : C.L x ∈ D.X := by
  obtain ⟨x,hx,rfl⟩ := hx
  rw [C.L_sq]
  exact D.X.smul_mem _ hx

theorem stableY {x : V} (hx : x ∈ D.Y) : C.J x ∈ D.Y := by
  obtain ⟨x,hx,rfl⟩ := hx
  rw [C.comm]
  exact D.LX (D.stable x hx)

theorem nullY {x y : V} (hx : x ∈ D.Y) (hy : y ∈ D.Y) : C.B x y = 0 := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  rw [C.B_L]
  exact D.null x hx y hy

theorem decompose (v : V) : ∃ x ∈ D.X, ∃ y ∈ D.Y, x+y = v :=
  Submodule.mem_sup.mp (show v ∈ D.X ⊔ D.Y from D.split.sup_eq_top.symm ▸ Submodule.mem_top)

def proj : End ℂ V := D.X.projection D.Y D.split

theorem proj_X {x : V} (hx : x ∈ D.X) : D.proj x = x :=
  Submodule.projection_apply_of_mem_left D.split hx

theorem proj_Y {y : V} (hy : y ∈ D.Y) : D.proj y = 0 :=
  Submodule.projection_apply_of_mem_right D.split hy

theorem proj_mem (v : V) : D.proj v ∈ D.X := (D.X.projectionOnto D.Y D.split v).prop

theorem split_X {v : V} (hv : D.proj v = v) : v ∈ D.X := hv ▸ D.proj_mem v

theorem split_Y {v : V} (hv : D.proj v = 0) : v ∈ D.Y := by
  obtain ⟨x,hx,y,hy,rfl⟩ := D.decompose v
  rw [map_add,D.proj_X hx,D.proj_Y hy,add_zero] at hv
  rwa [hv,zero_add]

end Frame

end BMSZ.Theory.SiegelSeed
