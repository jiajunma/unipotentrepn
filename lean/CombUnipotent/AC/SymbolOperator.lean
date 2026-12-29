import CombUnipotent.AC.FirstSymbolHomology

/-! # Act on the two filtered terms by representatives of symbols -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

variable {B : Type} [CommRing B] [Module B F.Gr] [Module B G.Gr]

namespace Arrow

variable (d : Arrow F G)

/-- A lift of one scalar. Multiplicativity in the scalar is not required.
The two operators are linear over the base only. -/
structure Lifts (b : B) where
  left : End k F.rees
  right : End k G.rees
  left_shift : ∀ x, left (F.shift x) = F.shift (left x)
  right_shift : ∀ x, right (G.shift x) = G.shift (right x)
  commute : ∀ x, d.lift (left x) = right (d.lift x)
  left_symbol : ∀ x, F.symbol (left x) = b • F.symbol x
  right_symbol : ∀ x, G.symbol (right x) = b • G.symbol x

variable {d} {b : B} (a : d.Lifts b)

theorem Lifts.right_power (n : ℕ) (x) :
    a.right ((G.shift ^ n) x) = (G.shift ^ n) (a.right x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,a.right_shift,ih,mul_apply_eq_comp]

include a in
theorem Lifts.gr_smul (x : F.Gr) : d.gr (b • x) = b • d.gr x := by
  obtain ⟨z,rfl⟩ := F.symbol_onto x
  rw [← a.left_symbol,d.gr_symbol,a.commute,a.right_symbol,d.gr_symbol]

/-- The scalar operation on cycles belongs to the symbol fibre. -/
def Lifts.cycle (c : d.gr.ker) : d.gr.ker :=
  ⟨b • c.val,by rw [LinearMap.mem_ker,a.gr_smul,show d.gr c.val = 0 from c.prop,smul_zero]⟩

def Lifts.onH : End k d.H :=
  d.lift.range.mapQ d.lift.range a.right (by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.left x,a.commute x⟩)

theorem Lifts.residue_natural (c : d.gr.ker) :
    d.residue (a.cycle c) = a.onH (d.residue c) := by
  obtain ⟨z,u,hz,hu⟩ := d.divide c
  rw [d.residue_apply c z u hz hu]
  exact d.residue_apply _ (a.left z) (a.right u)
    ((a.left_symbol z).trans (congrArg (b • ·) hz))
    (by rw [a.commute,hu,a.right_shift])

/-- If a symbol kills a cycle in homology, any commuting lift
kills its obstruction in the Rees cokernel. -/
theorem Lifts.kill_residue (i : Arrow J F) (h : ∀ x, d.base (i.base x) = 0)
    (c : d.gr.ker) (hc : b • c.val ∈ i.gr.range) :
    a.onH (d.residue c) = 0 := by
  rw [← a.residue_natural]
  exact boundary_zero i d h (show a.cycle c ∈ boundaries i d from hc)

end Arrow

end BMSZ.AC.Filtered
