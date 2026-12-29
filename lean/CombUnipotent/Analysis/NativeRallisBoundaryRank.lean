import CombUnipotent.Analysis.NativeRallisBoundaryColumns
import CombUnipotent.Analysis.NativeRallisBoundaryAlgebra
import CombUnipotent.Analysis.IntegralCycleFamilyWeakVisible

/-! # Strictly smaller support and the zero reading on the doubled orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical Fibres

variable {U : ClassicalGroup} {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {r : U.G → X →L[ℂ] X} {d : U.CoverData} {ys zs : DualPart}

/-- Rank inequalities may be relaxed in the direction of a larger orbit closure. -/
theorem Supported.mono (a : Supported d ys r)
    (b : ∀ n, (ys.drop n).sum ≤ (zs.drop n).sum) : Supported d zs r := by
  obtain ⟨L,g,m,hm⟩ := a
  have h : Polarized.output U.space zs ≤ Polarized.output U.space ys :=
    fun _ hp x hx hxs ↦ hp x hx (fun n ↦ (hxs n).trans (b n))
  exact ⟨L,g,m,Cycle.power_iff.mpr ((Ideal.pow_right_mono h m).trans (Cycle.power_iff.mp hm))⟩

theorem Supported.ranks (a : Supported d ys r) :
    ∃ L : Layers U.V X, Layers.Good (U.native.paths d.finite) U.native.K.subtype r L ∧
      ∀ x : Module.End ℂ U.V, Moment.point x ∈ Module.support (Poly U.V) L.Gr → Below x ys := by
  obtain ⟨L,g,m,hm⟩ := a
  refine ⟨L,g,fun x hx ↦ below_of_zero (D := (U.space.p : Set (Module.End ℂ U.V))) ?_⟩
  intro p hp
  apply RingHom.mem_ker.mp
  exact (Moment.point x).isPrime.mem_of_pow_mem m
    (Module.annihilator_le_of_mem_support hx ((Cycle.power_iff.mp hm) (Ideal.pow_mem_pow hp m)))

theorem Supported.zero (a : Supported d ys r)
    (b : ∃ n, (ys.drop n).sum < (zs.drop n).sum)
    {w : Orbit.SYD.Cycle} (hw : (Weak.actual d zs).has r w) : w = 0 := by
  obtain ⟨L,g,e⟩ := a.ranks
  obtain ⟨n,hn⟩ := b
  by_contra h
  obtain ⟨x,hx,hx'⟩ := Weak.visible d zs hw L g h
  exact hn.not_ge ((hx n).symm.le.trans (e x hx' n))

variable {s : Kind} {xs : DualPart} {q : Signs}
  (h : Setup s xs q) (hc : s = .Cstar) (hs : 2 ≤ first xs)

include h hc hs in
theorem smaller_ranks :
    (∀ n, ((outer xs).drop n).sum ≤ ((doubledOrbit s xs (q.1+q.2)).drop n).sum) ∧
      ((outer xs).drop 1).sum < ((doubledOrbit s xs (q.1+q.2)).drop 1).sum := by
  constructor
  · intro n
    rw [doubled_tails h hc]
    exact shift_tails _ _ _ hs n
  · rw [doubled_tails h hc]
    exact shift_strict _ _ _ (by decide : 0 < 2) hs

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
