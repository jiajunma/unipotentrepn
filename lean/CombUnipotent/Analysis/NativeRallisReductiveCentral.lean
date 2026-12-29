import CombUnipotent.Analysis.NativeRallisReductiveFinite
import CombUnipotent.Howe.CentralPolynomial

/-! # Central operators satisfy a monic polynomial -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep QuotientDual StarExact.Decay
open Symplectic.RadialGrowth Compact MeasureTheory Filter Topology
open HarishChandra LinearMap Polynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  {T : Module.End ℂ E}

attribute [local instance] right inv

theorem CW.local_polynomial (a : CW d π)
    (he : ∀ g, Commute T (π g).toLinearMap) (x : E) (hx : x ∈ finiteSpace K.subtype π) :
    ∃ p : ℂ[X], p.Monic ∧ aeval T p x = 0 := by
  have := Moment.separating (X := E)
  let r := HarishChandra.action K.subtype π
  have ha : FiniteTypes r :=
    finite_types a.admissible (fun y ↦ (a.strong y).comp continuous_subtypeVal)
  have : FiniteDimensional ℂ (orbit r x) := hx
  obtain ⟨U,hU,hu,hs⟩ := ha.saturate (orbit r x) (orbit_stable r x)
  have hr := hs T (fun k ↦ he k.val)
  let S := T.restrict hr
  have h := eval_intertwine (M := ⊤) (A := S) (B := T) U.subtype
    (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ rfl) S.charpoly
    (x := ⟨x,hu (self_mem_orbit r x)⟩) Submodule.mem_top
  rw [S.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at h
  exact ⟨S.charpoly,S.charpoly_monic,h.symm⟩

/-- Take a maximal closed kernel among monic polynomials in the
operator. The product with any local characteristic polynomial
enlarges this kernel and thus leaves it fixed. -/
theorem CW.central_polynomial (a : CW d π) (hc : Continuous T)
    (he : ∀ g, Commute T (π g).toLinearMap) :
    ∃ p : ℂ[X], p.Monic ∧ aeval T p = 0 := by
  have hs (p : ℂ[X]) (g : G) (x : E) (hx : aeval T p x = 0) :
      aeval T p (π g x) = 0 := by
    have eq := eval_intertwine (π g).toLinearMap (M := ⊤) (A := T) (B := T)
      (fun _ _ ↦ Submodule.mem_top) (fun y _ ↦ DFunLike.congr_fun (he g).symm.eq y) p
      (x := x) Submodule.mem_top
    rw [hx,map_zero] at eq
    exact eq.symm
  let N (p : ℂ[X]) : Invariant π :=
    ⟨LinearMap.ker (aeval T p),isClosed_eq (polynomial_continuous hc p) continuous_const,hs p⟩
  let S := {U | ∃ p : ℂ[X], p.Monic ∧ N p = U}
  obtain ⟨_,⟨p,hp,rfl⟩,hm⟩ := a.chains.1.has_min S ⟨N 1,1,monic_one,rfl⟩
  have hall : (finiteSpace K.subtype π : Set E) ⊆ ((N p).val : Set E) := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := a.local_polynomial he x hx
    have hl : N p ≤ N (q*p) := by
      intro y hy
      change aeval T (q*p) y = 0
      rw [map_mul,mul_apply_eq_comp,show aeval T p y = 0 from hy,map_zero]
    have heq := hl.eq_or_lt.resolve_right (hm (N (q*p)) ⟨_,hq.mul hp,rfl⟩)
    rw [heq]
    change aeval T (q*p) x = 0
    rw [mul_comm q p,map_mul,mul_apply_eq_comp,hxq,map_zero]
  exact ⟨p,hp,LinearMap.ext fun x ↦ show x ∈ (N p).val from
    closure_minimal hall (N p).property.1 (a.compact_dense x)⟩

end BMSZ.Analysis.OpenCell.Reductive
