import CombUnipotent.Analysis.IntegralCycleFamilyGlobalization

/-! # The source quotient and closed target of an intertwiner -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Globalization
open StarExact

variable {G X Y : Type} [Group G]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [ContinuousConstSMul ℂ Y]
  {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)}
  {p : X →L[ℂ] Y}

def quotient (t : G →* (X →L[ℂ] X)) (N : Submodule ℂ X)
    (hN : ∀ g x, x ∈ N → t g x ∈ N) : G →* ((X ⧸ N) →L[ℂ] (X ⧸ N)) where
  toFun g := N.liftQL (N.mkQL.comp (t g)) (fun x hx ↦
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr (hN g x hx)))
  map_one' := by
    ext y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change N.mkQ (t 1 x) = N.mkQ x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change N.mkQ (t (g*h) x) = N.mkQ (t g (t h x))
    rw [map_mul]
    rfl

theorem stable (he : ∀ g x, p (t g x) = r g (p x)) (g : G) (y : Y)
    (hy : y ∈ p.range.topologicalClosure) : r g y ∈ p.range.topologicalClosure := by
  have hm : Set.MapsTo (r g) (Set.range p) (Set.range p) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,he g x⟩
  exact hm.closure (r g).continuous hy

def reduced (p : X →L[ℂ] Y) : (X ⧸ p.ker) →L[ℂ] p.range.topologicalClosure :=
  p.ker.liftQL (p.codRestrict p.range.topologicalClosure
    (fun x ↦ p.range.le_topologicalClosure ⟨x,rfl⟩))
    (fun _ hx ↦ LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx)))

omit [IsTopologicalAddGroup X] in
theorem reduced_injective : Function.Injective (reduced p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := p.ker.mkQ_surjective z
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (LinearMap.mem_ker.mpr (congrArg Subtype.val hz))

theorem reduced_equivariant (he : ∀ g x, p (t g x) = r g (p x)) (g : G)
    (z : X ⧸ p.ker) :
    reduced p (quotient t p.ker (kernel_stable he) g z) =
      restricted r p.range.topologicalClosure (stable he) g (reduced p z) := by
  obtain ⟨x,rfl⟩ := p.ker.mkQ_surjective z
  exact Subtype.ext (he g x)

end Globalization

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
