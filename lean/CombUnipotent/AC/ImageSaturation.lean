import CombUnipotent.AC.FilteredArrow

/-! # The image filtration and all orders of the shift torsion -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

namespace Arrow

variable (d : Arrow F G)

theorem projection_lift (x : F.rees) :
    d.projection.lift (d.lift x) = 0 := by
  apply Subtype.ext
  funext i
  change d.base.range.mkQ (d.base (x.val i)) = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨_,rfl⟩

theorem projection_gr (x : F.Gr) : d.projection.gr (d.gr x) = 0 := by
  obtain ⟨v,rfl⟩ := F.symbol_onto x
  rw [gr_symbol,gr_symbol,d.projection_lift,map_zero]

/-- Clear a finite set of possibly distinct filtration denominators. -/
theorem clear_levels (x : G.rees) (h : d.projection.lift x = 0) :
    ∃ n : ℕ, (G.shift ^ n) x ∈ d.lift.range := by
  have ha (i : ℤ) : ∃ y, d.base y = x.val i ∧ (x.val i = 0 → y = 0) := by
    by_cases he : x.val i = 0
    · exact ⟨0,(map_zero d.base).trans he.symm,fun _ ↦ rfl⟩
    have hy : d.base.range.mkQ (x.val i) = 0 :=
      congrArg (fun z : d.image.rees ↦ z.val i) h
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hy
    obtain ⟨y,hy⟩ := hy
    exact ⟨y,hy,fun h ↦ (he h).elim⟩
  choose y hy hz using ha
  choose m hm using fun i ↦ F.exhaust (y i)
  obtain ⟨r,hr⟩ := (x.prop.2.image (fun i ↦ m i - i)).bddAbove
  let n := r.toNat
  have hp (i : ℤ) : y (i - n) ∈ F.piece i := by
    by_cases hx : x.val (i-n) = 0
    · rw [hz _ hx]
      exact (F.piece i).zero_mem
    have hle : m (i-n) - (i-n) ≤ r := hr ⟨i-n,hx,rfl⟩
    apply F.mono _ (hm (i-n))
    dsimp [n] at *
    omega
  have hs : (Function.support (fun i : ℤ ↦ y (i-n))).Finite := by
    refine (x.prop.2.image (fun i : ℤ ↦ i+n)).subset ?_
    exact fun i hi ↦ ⟨i-n,fun h ↦ hi (hz _ h),sub_add_cancel _ _⟩
  refine ⟨n,⟨fun i ↦ y (i-n),hp,hs⟩,Subtype.ext ?_⟩
  funext i
  exact (hy (i-n)).trans (G.shift_pow n x i).symm

/-- Equivalently, quotienting the Rees cokernel by all shift torsion
gives exactly the Rees space of the quotient with its image filtration. -/
theorem image_kernel :
    d.projection.lift.ker = Rees.saturation G.shift d.lift.range := by
  ext x
  rw [LinearMap.mem_ker,Rees.saturation_mem _ _ d.shift_stable]
  refine ⟨d.clear_levels x,?_⟩
  rintro ⟨n,y,hy⟩
  apply d.image.shift_pow_injective n
  rw [← lift_power,← hy,d.projection_lift,map_zero]

end Arrow

end BMSZ.AC.Filtered
