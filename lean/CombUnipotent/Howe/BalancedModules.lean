import CombUnipotent.Howe.BalancedAxes
import CombUnipotent.Howe.SheetSubspaces

/-! # Testing relations and invariant submodules on noncompact directions -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}
  [FiniteDimensional ℂ V]

theorem split_directions (a : Q.g) :
    ∃ (b : Q.k) (u : Coordinate V),
      (⟨b.val,(Q.mem_k.mp b.prop).1⟩ : Q.g) + direction Q u = a := by
  let b : Q.k := ⟨_,Q.compactPart_mem a.prop⟩
  obtain ⟨u,hu⟩ := direction_onto Q ⟨_,Q.noncompactPart_mem a.prop⟩
  refine ⟨b,u,?_⟩
  rw [hu]
  exact Subtype.ext (Q.cartan_sum _)

variable (M : HC s X) (N : HC s Y)

theorem balance_directions (hs : ClassicalCover s) (f : X →ₗ[ℂ] Y →ₗ[ℂ] U)
    (hk : ∀ g x y, f (M.K g x) (N.K g y) = f x y)
    (hd : ∀ u x y, f (M.D (direction Q u) x) y + f x (N.D (direction Q u) y) = 0)
    (a : Q.g) (x : X) (y : Y) : f (M.D a x) y + f x (N.D a y) = 0 := by
  obtain ⟨b,u,rfl⟩ := split_directions a
  simp only [map_add,LinearMap.add_apply]
  rw [add_add_add_comm,M.compact_balance N hs f hk b x y,hd,add_zero]

theorem stable_directions (hs : Sheet s) (L : Submodule ℂ X)
    (hk : ∀ k : s.realCompact, ∀ x ∈ L, M.K k.val x ∈ L)
    (hd : ∀ u x, x ∈ L → M.D (direction Q u) x ∈ L) : M.Invariant L := by
  have hh : M.Stable L := M.reg.stable hs hk
  refine ⟨hh,fun a x hx ↦ ?_⟩
  obtain ⟨b,u,rfl⟩ := split_directions a
  rw [map_add,LinearMap.add_apply]
  exact L.add_mem (M.compact_stable hh b hx) (hd u x hx)

end BMSZ.AC.HC
