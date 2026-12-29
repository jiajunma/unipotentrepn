import CombUnipotent.AC.ShiftDenominators
import CombUnipotent.AC.FilteredOperators

/-! # The canonical map from the symbol cokernel to the symbol of the image quotient -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

variable (B : Type) [CommRing B] [Module B J.Gr] [Module B F.Gr] [Module B G.Gr]
  (i : Arrow J F) (d : Arrow F G) [Module B d.image.Gr]

/-- Linearity of the actual three maps in the associated graded
sequence, for the action of the commutative symbol ring. -/
structure Compatible : Prop where
  prev : ∀ (b : B) x, i.gr (b • x) = b • i.gr x
  next : ∀ (b : B) x, d.gr (b • x) = b • d.gr x
  quot : ∀ (b : B) x, d.projection.gr (b • x) = b • d.projection.gr x

namespace Compatible

variable {B i d} (P : Compatible B i d)

def prevMap : J.Gr →ₗ[B] F.Gr where
  toFun := i.gr
  map_add' := map_add _
  map_smul' := P.prev

def nextMap : F.Gr →ₗ[B] G.Gr where
  toFun := d.gr
  map_add' := map_add _
  map_smul' := P.next

def quotientMap : G.Gr →ₗ[B] d.image.Gr where
  toFun := d.projection.gr
  map_add' := map_add _
  map_smul' := P.quot

/-- Zeroth homology of the symbol complex. -/
abbrev Coker := G.Gr ⧸ P.nextMap.range

def comparison : P.Coker →ₗ[B] d.image.Gr :=
  P.nextMap.range.liftQ P.quotientMap (by
    rintro _ ⟨x,rfl⟩
    exact d.projection_gr x)

theorem comparison_mk (x : G.Gr) :
    P.comparison (P.nextMap.range.mkQ x) = d.projection.gr x := rfl

theorem comparison_symbol (x : G.rees) :
    P.comparison (P.nextMap.range.mkQ (G.symbol x)) =
      d.image.symbol (d.projection.lift x) := rfl

theorem comparison_onto : Function.Surjective P.comparison := by
  intro y
  obtain ⟨x,hx⟩ := d.gr_onto y
  exact ⟨P.nextMap.range.mkQ x,hx⟩

/-- Equivariance before localization. This also covers semilinear
operators acting through a change of the polynomial coordinates. -/
theorem comparison_commutes (u : G.Gr → G.Gr) (v : P.Coker → P.Coker)
    (w : d.image.Gr → d.image.Gr)
    (hv : ∀ x, v (P.nextMap.range.mkQ x) = P.nextMap.range.mkQ (u x))
    (hw : ∀ x, w (d.projection.gr x) = d.projection.gr (u x)) (y : P.Coker) :
    P.comparison (v y) = w (P.comparison y) := by
  obtain ⟨x,rfl⟩ := P.nextMap.range.mkQ_surjective y
  rw [hv,comparison_mk,comparison_mk,hw]

theorem coker_torsion (S : Submonoid B) (h : ∀ x, d.base (i.base x) = 0)
    (ha : ∀ s : S, Nonempty (d.Lifts (s : B))) (hc : Arrow.Clears i d S)
    (y : P.Coker) (hy : P.comparison y = 0) :
    ∃ s : S, (s : B) • y = 0 := by
  obtain ⟨x,rfl⟩ := P.nextMap.range.mkQ_surjective y
  obtain ⟨s,hs⟩ := Arrow.symbol_kernel i d S h ha hc x hy
  refine ⟨s,?_⟩
  rw [← map_smul,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact hs

end Compatible

end BMSZ.AC.Filtered
