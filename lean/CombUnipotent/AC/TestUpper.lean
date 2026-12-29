import CombUnipotent.AC.JointTests
import CombUnipotent.AC.TestConjugate
import CombUnipotent.AC.FiniteCharts

/-! # Upper bound by adjoining coordinates along stabilizer cosets -/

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



variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem joint_bound (h : GroupBound Q)
    {n r : ℕ} {T : Set (Module.End ℂ V)}
    {f : Module.End ℂ V → Fin n → ℂ}
    (hf : ∀ i, (fun y ↦ f y i) ∈ Zariski.functions (Module.End ℂ V))
    (hd : Dominant T f) (L : Module.End ℂ V →ₗ[ℂ] Fin r → ℂ)
    (hh : ∀ y ∈ T, Dominant {z ∈ matrices Q | f z = f y} L) : n+r ≤ finrank ℂ Q.k := by
  refine h _ _ ?_ ((hd.joint hh).reindex finSumFinEquiv.symm)
  intro i
  change (fun y ↦ Sum.elim (f y) (L y) (finSumFinEquiv.symm i)) ∈ _
  cases finSumFinEquiv.symm i with
  | inl j => exact hf j
  | inr j => exact Zariski.linear ((LinearMap.proj j).comp L)

theorem rank_null (Q : ClassicalSpace V) (x : Module.End ℂ V) :
    rankAt Q.k x + finrank ℂ (central Q x) = finrank ℂ Q.k := by
  have h :=
    ((ClassicalSpace.PolarOrbit.Infinitesimal.ad x).domRestrict Q.k).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq Q.k,Submodule.map_comap_subtype] at h
  exact h

/-- One choice of projection works on a piece with dominant base image.
Its translated stabilizer lies in the fibre through each point of that piece. -/
theorem orbit_test (hb : GroupBound Q) (ht : TangentCoordinates Q)
    {x : Module.End ℂ V} (hx : x ∈ Q.g) :
    TestBound (Mode.graded.orbit Q x) (rankAt Q.k x) := by
  intro n f hf hd
  let U := central Q x
  obtain ⟨s,hs,hh⟩ := finite_splits U
  let := hs.fintype
  let T (l : s) : Set (Module.End ℂ V) :=
    {y | ∃ g : Q.complexK, g.val.toLinearMap = y ∧
      Function.Surjective (l.val.comp (leftMap U g.val.toLinearMap))}
  obtain ⟨l,hl⟩ := (pull_action hd).cover T (by
    rintro _ ⟨g,rfl⟩
    obtain ⟨l,hl,he⟩ := hh g.val
    exact ⟨⟨l,hl⟩,g,rfl,he⟩)
  let b := (finBasis ℂ U).equivFun
  let L := b.toLinearMap.comp l.val
  apply Nat.le_of_add_le_add_right (b := finrank ℂ (central Q x))
  rw [rank_null]
  refine joint_bound hb (fun i ↦ regular_pull (regular_action Q x) (hf i)) hl L ?_
  rintro _ ⟨g,rfl,hg⟩
  have he := (ht x hx).2 g _ L (b.surjective.comp hg)
  exact he.mono (fun y hy ↦ ⟨(coset_fibre g x hy).1,congrArg f (coset_fibre g x hy).2⟩)

end BMSZ.AC.Boundary
