import CombUnipotent.AC.LaurentRelations

/-! # Kernel on the given filtered surjection and the transported symbols -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

variable (a : G → Operator F 0) (X : I → Operator F 1)

variable (d : Arrow F J) (hi : ∀ n, (F.piece n).map d.base = J.piece n)
  (hr : d.base.ker = underlying a X)

include hi in
theorem filtered_onto : Function.Surjective d.lift := by
  intro y
  have h (i : ℤ) : ∃ x, x ∈ F.piece i ∧ d.base x = y.val i ∧
      (y.val i = 0 → x = 0) := by
    by_cases he : y.val i = 0
    · exact ⟨0,(F.piece i).zero_mem,(map_zero _).trans he.symm,fun _ ↦ rfl⟩
    have hy := y.prop.1 i
    rw [← hi i] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨x,hx,hxy,fun h ↦ (he h).elim⟩
  choose x hx he hz using h
  exact ⟨⟨x,hx,y.prop.2.subset fun i hi h ↦ hi (hz i h)⟩,Subtype.ext <| funext he⟩

include hr in
theorem quotient_kernel : d.lift.ker = Rees.saturation F.shift (upstairs a X) := by
  ext u
  rw [LinearMap.mem_ker,laurent_saturation]
  constructor
  · intro hu i
    rw [← hr,LinearMap.mem_ker]
    exact congrArg (fun y : J.rees ↦ y.val i) hu
  intro hu
  exact Subtype.ext <| funext fun i ↦ LinearMap.mem_ker.mp (hr.symm ▸ hu i)

include hi hr

theorem quotient_symbol_kernel :
    d.gr.ker = (Rees.saturation F.shift (upstairs a X)).map F.symbol := by
  rw [← quotient_kernel a X d hr]
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro hv
    obtain ⟨u,rfl⟩ := F.symbol_onto v
    rw [d.gr_symbol,J.symbol_eq_zero] at hv
    obtain ⟨w,hw⟩ := hv
    obtain ⟨z,rfl⟩ := filtered_onto d hi w
    exact ⟨u - F.shift z,LinearMap.mem_ker.mpr (by rw [map_sub,d.lift_shift,hw,sub_self]),
      by rw [map_sub,F.symbol_shift,sub_zero]⟩
  rintro ⟨u,h,rfl⟩
  rw [d.gr_symbol,LinearMap.mem_ker.mp h,map_zero]

variable {Y Z : Type} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {b : G → End k Y} {D : I → End k Y} {p : F.rees →ₗ[k] Y}
  (H : Presentation (fun g ↦ (a g).lift) b F.shift p (fun i ↦ (X i).lift) D)
  {q : J.rees →ₗ[k] Z} {g : Y →ₗ[k] Z}
  (hq : q.ker = J.shift.range) (hg : ∀ u, g (p u) = q (d.lift u))

include H hq hg

/-- The reduction maps need not have the syntactic type of a Rees
quotient. Both may take values in the concrete symbol spaces. -/
theorem transported_kernel : g.ker = (Rees.saturation F.shift (upstairs a X)).map p := by
  rw [← quotient_kernel a X d hr]
  exact symbol_kernel H (filtered_onto d hi) d.lift_shift hq hg

theorem kill_kernel {Q : End k F.rees} {P : End k Y}
    (L : Lift (fun g ↦ (a g).lift) F.shift p (fun i ↦ (X i).lift) Q P)
    (C : Clears D P) {v : Y} (hv : g v = 0) :
    ∃ n : ℕ, (P ^ n) v ∈ relations b D := by
  apply kill_image H L C
  rw [← transported_kernel a X d hi hr H hq hg]
  exact hv

end BMSZ.AC.Relative
