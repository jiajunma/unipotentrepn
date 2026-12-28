import CombUnipotent.Theory.GoodIntegralOscillatorCWChainMap

/-! # Strict steps detected by a compact admissible quotient and its kernel -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Sharp
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

variable {X Y Z : Type}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    {t : R.G →* (X →L[ℂ] X)} {u : R.G →* (Y →L[ℂ] Y)}
    {v : R.G → Z →L[ℂ] Z} {M N : Submodule ℂ X}
    (a : ModuleOf R t) (b : ModuleOf R u) (r : Rank R u)
    (p : X →L[ℂ] Y) (i : Z →L[ℂ] X)
    (ep : ∀ g x, p (t g x) = u g (p x))
    (ei : ∀ g z, i (v g z) = t g (i z))
    (hk : ∀ x, p x = 0 → ∃ z, i z = x) (hi : Function.Injective i)

include a b r ep hk in
theorem strict_closure [ContinuousConstSMul ℂ Y]
    (hM : Subrepresentation t M) (hN : Subrepresentation t N) (hlt : M < N) :
    (M.map p.toLinearMap).topologicalClosure ≠ (N.map p.toLinearMap).topologicalClosure ∨
      M.comap i.toLinearMap ≠ N.comap i.toLinearMap := by
  by_contra! e
  have := a.frechet.poly
  have := a.frechet.t2
  let U : Invariant t := ⟨N,hN⟩
  let V : Invariant t := ⟨M,hM⟩
  refine hlt.not_ge (closed_span a.inverse R.native.separates a.accepts U V ?_)
  intro x hx hv
  let f := p.comp M.subtypeL
  have hc : p x ∈ closure (Set.range f) := by
    have he : p x ∈ (M.map p.toLinearMap).topologicalClosure := by
      rw [e.1]
      exact (N.map p.toLinearMap).le_topologicalClosure ⟨x,hx,rfl⟩
    refine closure_mono (s := (M.map p.toLinearMap : Set Y)) ?_ he
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨y,hy⟩ := finite_lift (a.sub M hM.1 hM.2) b r f
    (fun g z ↦ ep g z.val) (p x) hc (FiniteOrbit.map (σ := t) (ρ := u) p ep hv)
  have hp : p (x - y.val) = 0 := by
    change p y.val = p x at hy
    rw [map_sub,hy,sub_self]
  obtain ⟨z,hz⟩ := hk _ hp
  have hz' : z ∈ M.comap i.toLinearMap := by
    rw [e.2]
    change i z ∈ N
    rw [hz]
    exact N.sub_mem hx (hlt.le y.prop)
  change i z ∈ M at hz'
  rw [hz] at hz'
  exact show x ∈ M by simpa only [sub_add_cancel] using M.add_mem hz' y.prop

end Sharp
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
