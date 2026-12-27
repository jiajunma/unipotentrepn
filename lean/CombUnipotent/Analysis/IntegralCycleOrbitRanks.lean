import CombUnipotent.Analysis.IntegralCycleIndices

/-! # One matrix for each open orbit in all six types -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x y : Module.End ℂ V} {a : ℂ} {xs : DualPart}


open Graded
variable {j : SYD.Point} {E F : ILS}

def representative (C : ClassicalSpace V) (xs : DualPart) (j : SYD.Point) : Module.End ℂ V :=
  if h : j ∈ indices C xs then h.choose else 0

omit [FiniteDimensional ℂ V] in
theorem representative_spec (h : j ∈ indices C xs) :
    representative C xs j ∈ C.p ∧ HasColumns (representative C xs j) xs ∧
    ∃ E : ILS, Fits C (representative C xs j) E ∧ SYD.point E.unmark = j := by
  rw [representative,dite_eq_left h]
  exact h.choose_spec

def orbitRanks (C : ClassicalSpace V) (xs : DualPart) : OrbitRanks V xs where
  points := (indices_finite C xs).toFinset
  matrix := representative C xs
  column _ hj := (representative_spec ((indices_finite C xs).mem_toFinset.mp hj)).2.1
  ideal := output C xs
  vanish j hj := by
    obtain ⟨hx,hc,_⟩ := representative_spec ((indices_finite C xs).mem_toFinset.mp hj)
    exact fun _ hp ↦ RingHom.mem_ker.mpr (hp _ hx (fun n ↦ (hc n).le))

theorem orbitRanks_mem : j ∈ (orbitRanks C xs).points ↔ j ∈ indices C xs :=
  (indices_finite C xs).mem_toFinset

theorem orbitRanks_placed (C : ClassicalSpace V) (xs : DualPart) : Placed C (orbitRanks C xs) := by
  refine ⟨rfl,fun j hj ↦ ?_⟩
  obtain ⟨hx,_,hE⟩ := representative_spec (orbitRanks_mem.mp hj)
  exact ⟨hx,hE⟩

theorem Placed.compare {O : OrbitRanks V xs} (h : Placed C O)
    (hj : j ∈ O.points) (hx : x ∈ C.p) (hn : IsNilpotent x) (he : Fits C x E) :
    SYD.point E.unmark = j ↔ ∃ i ∈ C.complexK, i.conj x = O.matrix j := by
  obtain ⟨hy,F,hf,rfl⟩ := h.2 j hj
  rw [point_iff he hf,same_iff hx hy hn (O.column _ hj).nilpotent]

theorem orbitRanks_fits (hx : x ∈ C.p) (hc : HasColumns x xs) (h : Fits C x E) :
    SYD.point E.unmark ∈ (orbitRanks C xs).points := orbitRanks_mem.mpr ⟨x,hx,hc,E,h,rfl⟩

theorem orbitRanks_unique (hx : x ∈ C.p) (hc : HasColumns x xs) :
    ∃! j : (orbitRanks C xs).points, ∃ i ∈ C.complexK,
      i.conj x = (orbitRanks C xs).matrix j := by
  have he := read_matrix C hc.kill
  have h := orbitRanks_placed C xs
  let j := orbitRanks_fits hx hc he
  refine ⟨⟨_,j⟩,(h.compare j hx hc.nilpotent he).mp rfl,?_⟩
  exact fun k hk ↦ Subtype.ext ((h.compare k.prop hx hc.nilpotent he).mpr hk).symm

end BMSZ.Analysis.SectionTen.Moment.Cycle
