import CombUnipotent.AC.ShiftBoundary

/-! # The connecting map onto the first shift kernel -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

namespace Arrow

variable (i : Arrow J F) (d : Arrow F G)

def boundaries : Submodule k d.gr.ker := i.gr.range.comap d.gr.ker.subtype

abbrev first := d.gr.ker ⧸ boundaries i d

theorem boundary_zero (h : ∀ x, d.base (i.base x) = 0) :
    boundaries i d ≤ d.residue.ker := by
  intro c hc
  obtain ⟨x,hx⟩ := hc
  obtain ⟨z,rfl⟩ := J.symbol_onto x
  have hz : F.symbol (i.lift z) = c.val := hx
  exact (d.residue_apply c _ 0 hz ((chain_lift i d h z).trans (map_zero _).symm)).trans
    (map_zero _)

/-- On first symbol homology divide the lifted differential by the
shift and take the class in the Rees cokernel. -/
def connecting (h : ∀ x, d.base (i.base x) = 0) : first i d →ₗ[k] d.H :=
  (boundaries i d).liftQ d.residue (boundary_zero i d h)

theorem connecting_mk (h : ∀ x, d.base (i.base x) = 0) (c : d.gr.ker) :
    connecting i d h ((boundaries i d).mkQ c) = d.residue c := rfl

theorem first_kernel (h : ∀ x, d.base (i.base x) = 0) :
    (connecting i d h).range = d.parameter.ker := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨c,rfl⟩ := (boundaries i d).mkQ_surjective a
    obtain ⟨z,u,hz,hu⟩ := d.divide c
    rw [connecting_mk,d.residue_apply c z u hz hu,parameter_mk,← hu,
      ← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨z,rfl⟩
  obtain ⟨u,rfl⟩ := d.lift.range.mkQ_surjective v
  rw [parameter_mk,← LinearMap.mem_ker,Submodule.ker_mkQ]
  rintro ⟨z,hz⟩
  have hc : F.symbol z ∈ d.gr.ker := by
    rw [LinearMap.mem_ker,gr_symbol,hz,G.symbol_shift]
  exact ⟨(boundaries i d).mkQ ⟨_,hc⟩,d.residue_apply _ z u rfl hz⟩

end Arrow

end BMSZ.AC.Filtered
