import CombUnipotent.Howe.ProjectionBoundary
import CombUnipotent.Howe.SmoothCoordinates
import CombUnipotent.AC.LinearDetection

/-!
# A good filtration sent through the compact-finite inclusion

Push an arbitrary algebraic filtration to the actual action.
Injectivity on the compact-finite vectors implies injectivity on
graded modules for precisely this image filtration. The induced
map is onto even though the original inclusion need not be.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
variable {V X E : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E]
  (F : Layers V X) (i : X →ₗ[ℂ] E) (b : Coordinate V → Module.End ℂ E)
  (hi : Function.Injective i) (h : ∀ a x, i (F.act a x) = b a (i x))

include hi in
theorem graded_inclusion : Function.Injective (F.maps i b h).induced := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  rw [Layers.Maps.induced_mk] at hx
  have m := (Submodule.Quotient.mk_eq_zero _).mp hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  obtain ⟨y,hy,e⟩ := m n
  exact hi (show i y = i (z.val (n+1)) from e) ▸ hy

def graded_image (hi : Function.Injective i) : F.Gr ≃ₗ[Poly V] (F.image i b h).Gr :=
  LinearEquiv.ofBijective (F.maps i b h).induced
    ⟨graded_inclusion F i b hi h,F.onto_image i b h⟩

variable [TopologicalSpace E] [IsTopologicalAddGroup E]
  {S : ClassicalGroup} {d : S.CoverData} {t : S.G →* (E →L[ℂ] E)}
  {s : Cover (ClassicalLift.Points S) S.space} {M : HC s X} {j : X →ₗ[ℂ] E}

theorem image_good (r : RealizesFinite d t M j) (L : Layers S.V X) (g : AC.Good L M.K)
    (D : Differential (S.native.paths d.finite) t)
    (e : ∀ a x, j (L.act a x) = D.act a (j x)) :
    Layers.Good (S.native.paths d.finite) S.native.K.subtype t (L.image j D.act e) := by
  have := g.fg
  refine ⟨fun x ↦ by rw [map_one];rfl,fun a b x ↦ by rw [map_mul];rfl,
    ⟨D,rfl⟩,?_,?_,?_,L.image_finite j D.act e⟩
  · rintro n k _ ⟨x,hx,rfl⟩
    exact ⟨_,g.stable _ n x hx,r.compact k x⟩
  · intro n
    have := g.finite n
    exact inferInstanceAs (FiniteDimensional ℂ ((L.space n).map j))
  intro x hx
  have h' : x ∈ LinearMap.range j := by rw [r.image];exact hx
  obtain ⟨y,rfl⟩ := h'
  obtain ⟨n,hn⟩ := g.exhaustive y
  exact ⟨n,y,hn,rfl⟩

end BMSZ.Theory.Paper.Howe
