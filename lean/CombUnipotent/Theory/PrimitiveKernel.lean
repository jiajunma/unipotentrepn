import CombUnipotent.Theory.PacketDet
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # The ideal in (2.2), the two-sided annihilator and the two summands for (12.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen
open Filter Topology

namespace Annihilator

variable {R E : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
    {d : R →ₐ[ℂ] Module.End ℂ E} {I J : TwoSidedIdeal R}

/-- The algebraic kernel of the differentiated action as a two-sided ideal. -/
def ideal (d : R →ₐ[ℂ] Module.End ℂ E) : TwoSidedIdeal R := TwoSidedIdeal.ker d

theorem mem {r : R} : r ∈ ideal d ↔ ∀ x, d r x = 0 := by
  rw [ideal,TwoSidedIdeal.mem_ker]
  exact LinearMap.ext_iff

theorem coe (d : R →ₐ[ℂ] Module.End ℂ E) :
    (ideal d : Set R) = annihilator d := Set.ext fun _ ↦ mem

theorem proper [Nontrivial E] (d : R →ₐ[ℂ] Module.End ℂ E) : ideal d ≠ ⊤ := by
  intro he
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hw := (mem (d := d) (r := 1)).mp (by rw [he]; trivial) x
  rw [map_one] at hw
  exact hx hw

theorem maximal [Nontrivial E] (hI : IsCoatom I) :
    I ≤ ideal d ↔ ideal d = I := by
  constructor
  · intro h
    by_contra hn
    exact proper d (hI.2 _ (lt_of_le_of_ne h (Ne.symm hn)))
  · exact fun h ↦ le_of_eq h.symm

/-- Common kernel of an ideal on the smooth space. -/
def block (d : R →ₐ[ℂ] Module.End ℂ E) (I : TwoSidedIdeal R) : Submodule ℂ E where
  carrier := {x | ∀ r ∈ I, d r x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy r hr := by rw [map_add,hx r hr,hy r hr,zero_add]
  smul_mem' a x hx r hr := by rw [map_smul,hx r hr,smul_zero]

theorem block_mem {x : E} : x ∈ block d I ↔ ∀ r ∈ I, d r x = 0 := Iff.rfl

theorem block_top : block d I = ⊤ ↔ I ≤ ideal d := by
  constructor
  · exact fun h r hr ↦ mem.mpr fun x ↦ block_mem.mp (by rw [h]; trivial : x ∈ block d I) r hr
  · exact fun h ↦ top_unique fun x _ ↦ block_mem.mpr fun r hr ↦ mem.mp (h hr) x

theorem divide (h : I ⊓ J ≤ ideal d) (x : E) {r : R} (hr : r ∈ J) :
    d r x ∈ block d I := by
  intro s hs
  have hw := mem.mp (h (show s * r ∈ I ⊓ J from ⟨I.mul_mem_right s r hs,J.mul_mem_left s r hr⟩)) x
  rw [map_mul] at hw
  exact hw

theorem block_bot (h : I ⊓ J ≤ ideal d) (h₀ : block d I = ⊥) : J ≤ ideal d := by
  intro r hr
  refine mem.mpr fun x ↦ ?_
  have ht := divide h x hr
  rwa [h₀,Submodule.mem_bot] at ht

omit [Algebra ℂ R] in
theorem separate (hI : IsCoatom I) (hJ : IsCoatom J) (hne : I ≠ J) :
    ∃ p ∈ I, ∃ q ∈ J, p + q = 1 := by
  apply (TwoSidedIdeal.mem_sup (I := I) (J := J)).mp
  rw [hI.sup_eq_top_of_ne hJ hne]
  exact TwoSidedIdeal.mem_top _

theorem disjoint (hI : IsCoatom I) (hJ : IsCoatom J) (hne : I ≠ J) :
    Disjoint (block d I) (block d J) := by
  obtain ⟨p,hp,q,hq,e⟩ := separate hI hJ hne
  apply (Submodule.disjoint_def).mpr
  intro x hx hy
  have he := congrArg (fun t ↦ d t x) e
  change d (p+q) x = d 1 x at he
  rw [map_add,LinearMap.add_apply,block_mem.mp hx p hp,block_mem.mp hy q hq,zero_add,map_one] at he
  exact he.symm

theorem total (hI : IsCoatom I) (hJ : IsCoatom J) (hne : I ≠ J)
    (h : I ⊓ J ≤ ideal d) : block d I ⊔ block d J = ⊤ := by
  obtain ⟨p,hp,q,hq,e⟩ := separate hI hJ hne
  apply top_unique
  intro x _
  refine Submodule.mem_sup.mpr ⟨d q x,divide h x hq,d p x,divide (by rwa [inf_comm]) x hp,?_⟩
  rw [add_comm,← LinearMap.add_apply,← map_add,e,map_one]
  rfl

end Annihilator

end BMSZ.Theory
