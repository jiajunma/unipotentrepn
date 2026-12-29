import CombUnipotent.AC.OrbitParity
import CombUnipotent.AC.Boundary

/-! # A finite cover of the entire proper boundary by smaller full shapes -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}


variable [FiniteDimensional ℂ V] {ys zs : DualPart}

/-- Distinct lists with extra zero columns can give the same shape.
Use the geometric difference itself. -/
def ProperShape (Q : ClassicalSpace V) (ys zs : DualPart) : Prop :=
  (shape Q zs).Nonempty ∧ shape Q zs ⊆ shapeClosure Q ys \ shape Q ys

theorem proper_of_point (hy : (shape Q ys).Nonempty) {x : Module.End ℂ V}
    (hx : x ∈ shapeClosure Q ys \ shape Q ys) (hz : x ∈ shape Q zs) :
    ProperShape Q ys zs := by
  refine ⟨⟨x,hz⟩,?_⟩
  intro y h
  have e (n) : powerRank y n = powerRank x n := (h.2 n).trans (hz.2 n).symm
  constructor
  · rw [closure_eq hy]
    exact ⟨h.1,fun n ↦ (e n).le.trans ((closure_rank Q ys hx.1).2 n)⟩
  intro h'
  exact hx.2 ⟨hz.1,fun n ↦ (e n).symm.trans (h'.2 n)⟩

def diagrams (n d : ℕ) : Finset DualPart :=
  Finset.univ.image (fun a : Fin n → Fin (d+1) ↦ List.ofFn fun i ↦ (a i).val)

theorem diagram_mem (x : Module.End ℂ V) (n : ℕ) :
    jordanColumns x n ∈ diagrams n (finrank ℂ V) := by
  let a : Fin n → Fin (finrank ℂ V + 1) := fun i ↦
    ⟨column x i.val,Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
  refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
  apply List.ext_getElem
  · simp only [jordanColumns,List.length_ofFn,List.length_map,List.length_range]
  intro i hi hj
  simp only [List.getElem_ofFn,jordanColumns,List.getElem_map,List.getElem_range]
  rfl

/-- All products and bounds below use this finite set. It can be empty. -/
def boundaryShapes (Q : ClassicalSpace V) (ys : DualPart) : Finset DualPart :=
  (diagrams ys.length (finrank ℂ V)).filter (ProperShape Q ys)

theorem boundary_shapes (hy : (shape Q ys).Nonempty) (x : Module.End ℂ V) :
    x ∈ shapeClosure Q ys \ shape Q ys ↔ ∃ zs ∈ boundaryShapes Q ys, x ∈ shape Q zs := by
  constructor
  · intro hx
    have hr := closure_rank Q ys hx.1
    have he := hr.2 ys.length
    rw [List.drop_length,List.sum_nil] at he
    have hz : x ^ ys.length = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he))
    have hs : x ∈ shape Q (jordanColumns x ys.length) := ⟨hr.1,nilpotent_columns hz⟩
    exact ⟨_,Finset.mem_filter.mpr ⟨diagram_mem _ _,proper_of_point hy hx hs⟩,hs⟩
  rintro ⟨zs,hm,hz⟩
  exact (Finset.mem_filter.mp hm).2.2 hz

end BMSZ.AC.Boundary
