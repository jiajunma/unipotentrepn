import CombUnipotent.AC.ImageSaturation

/-! # Lift a symbol cycle and divide its boundary by the shift -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

namespace Arrow

variable (i : Arrow J F) (d : Arrow F G)

theorem chain_lift (h : ∀ x, d.base (i.base x) = 0) (x : J.rees) :
    d.lift (i.lift x) = 0 :=
  Subtype.ext <| funext fun r ↦ h (x.val r)

theorem chain_gr (h : ∀ x, d.base (i.base x) = 0) (x : J.Gr) :
    d.gr (i.gr x) = 0 := by
  obtain ⟨z,rfl⟩ := J.symbol_onto x
  rw [gr_symbol,gr_symbol,chain_lift i d h,map_zero]

/-- Cokernel on the Rees terms, before removing torsion. -/
abbrev H := G.rees ⧸ d.lift.range

def parameter : End k d.H :=
  d.lift.range.mapQ d.lift.range G.shift d.shift_stable

theorem parameter_mk (u : G.rees) :
    d.parameter (d.lift.range.mkQ u) = d.lift.range.mkQ (G.shift u) := rfl

theorem divide (c : d.gr.ker) :
    ∃ z : F.rees, ∃ u : G.rees, F.symbol z = c.val ∧ d.lift z = G.shift u := by
  obtain ⟨z,hz⟩ := F.symbol_onto c.val
  have hu : G.symbol (d.lift z) = 0 := by
    rw [← gr_symbol,hz]
    exact c.prop
  obtain ⟨u,hu⟩ := (G.symbol_eq_zero _).1 hu
  exact ⟨z,u,hz,hu.symm⟩

theorem residue_exists (c : d.gr.ker) :
    ∃ v : d.H, ∀ z u, F.symbol z = c.val → d.lift z = G.shift u →
      v = d.lift.range.mkQ u := by
  obtain ⟨z,u,hz,hu⟩ := d.divide c
  refine ⟨d.lift.range.mkQ u,fun z' u' hz' hu' ↦ ?_⟩
  have ht : F.symbol (z-z') = 0 := by rw [map_sub,hz,hz',sub_self]
  obtain ⟨w,hw⟩ := (F.symbol_eq_zero _).1 ht
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨w,G.shift_injective ?_⟩
  rw [← d.lift_shift,hw,map_sub,hu,hu',map_sub]

/-- The obstruction on cycles. Its value is independent of both choices. -/
def residue : d.gr.ker →ₗ[k] d.H where
  toFun c := (d.residue_exists c).choose
  map_add' a b := by
    obtain ⟨x,u,hx,hu⟩ := d.divide a
    obtain ⟨y,v,hy,hv⟩ := d.divide b
    rw [(d.residue_exists a).choose_spec x u hx hu,
      (d.residue_exists b).choose_spec y v hy hv,← map_add]
    exact (d.residue_exists (a+b)).choose_spec (x+y) (u+v)
      (by rw [map_add,hx,hy]; rfl) (by rw [map_add,hu,hv,map_add])
  map_smul' r a := by
    obtain ⟨x,u,hx,hu⟩ := d.divide a
    rw [(d.residue_exists a).choose_spec x u hx hu,RingHom.id_apply,← map_smul]
    exact (d.residue_exists (r • a)).choose_spec (r • x) (r • u)
      (by rw [map_smul,hx]; rfl) (by rw [map_smul,hu,map_smul])

theorem residue_apply (c : d.gr.ker) (z : F.rees) (u : G.rees)
    (hz : F.symbol z = c.val) (hu : d.lift z = G.shift u) :
    d.residue c = d.lift.range.mkQ u :=
  (d.residue_exists c).choose_spec z u hz hu

end Arrow

end BMSZ.AC.Filtered
