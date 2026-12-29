import CombUnipotent.AC.LaurentLevels

/-! # Maps on Rees terms and the exact image filtration -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

namespace Arrow

variable (d : Arrow F G)

def lift : F.rees →ₗ[k] G.rees where
  toFun x := ⟨fun i ↦ d.base (x.val i),by
    refine ⟨fun i ↦ d.maps i _ (x.prop.1 _),x.prop.2.subset ?_⟩
    exact fun i hi h ↦ hi ((congrArg d.base h).trans (map_zero _))⟩
  map_add' x y := Subtype.ext <| funext fun i ↦ map_add d.base (x.val i) (y.val i)
  map_smul' c x := Subtype.ext <| funext fun i ↦ map_smul d.base c (x.val i)

theorem lift_shift (x : F.rees) : d.lift (F.shift x) = G.shift (d.lift x) := rfl

theorem lift_power (n : ℕ) (x : F.rees) :
    d.lift ((F.shift ^ n) x) = (G.shift ^ n) (d.lift x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,d.lift_shift,ih,pow_succ',mul_apply_eq_comp]

theorem shift_stable (x : G.rees) (h : x ∈ d.lift.range) :
    G.shift x ∈ d.lift.range := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨F.shift y,d.lift_shift y⟩

def gr : F.Gr →ₗ[k] G.Gr :=
  F.shift.range.mapQ G.shift.range d.lift (by
    rintro _ ⟨x,rfl⟩
    exact ⟨d.lift x,(d.lift_shift x).symm⟩)

theorem gr_symbol (x : F.rees) :
    d.gr (F.symbol x) = G.symbol (d.lift x) := rfl

/-- Image filtration, on the cokernel of the original map. -/
def image : Levels k (Y ⧸ d.base.range) where
  piece i := (G.piece i).map d.base.range.mkQ
  mono _ _ h := Submodule.map_mono (G.mono h)
  exhaust y := by
    obtain ⟨x,rfl⟩ := d.base.range.mkQ_surjective y
    obtain ⟨i,h⟩ := G.exhaust x
    exact ⟨i,x,h,rfl⟩

def projection : Arrow G d.image where
  base := d.base.range.mkQ
  maps _ x h := ⟨x,h,rfl⟩

theorem projection_onto : Function.Surjective d.projection.lift := by
  intro y
  have h (i : ℤ) : ∃ x, x ∈ G.piece i ∧ d.base.range.mkQ x = y.val i ∧
      (y.val i = 0 → x = 0) := by
    by_cases he : y.val i = 0
    · exact ⟨0,(G.piece i).zero_mem,(map_zero _).trans he.symm,fun _ ↦ rfl⟩
    obtain ⟨x,hx,hxy⟩ := y.prop.1 i
    exact ⟨x,hx,hxy,fun h ↦ (he h).elim⟩
  choose x hx he hz using h
  exact ⟨⟨x,hx,y.prop.2.subset fun i hi h ↦ hi (hz i h)⟩,Subtype.ext <| funext he⟩

theorem gr_onto : Function.Surjective d.projection.gr := by
  intro y
  obtain ⟨v,rfl⟩ := d.image.symbol_onto y
  obtain ⟨x,rfl⟩ := d.projection_onto v
  exact ⟨_,d.projection.gr_symbol x⟩

end Arrow

end BMSZ.AC.Filtered
