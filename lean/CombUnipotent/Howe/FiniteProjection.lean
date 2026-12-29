import CombUnipotent.Howe.FiniteImage
import CombUnipotent.Analysis.NativeFirstLift

/-!
# Compact-finite vectors under a continuous equivariant surjection

The image of the compact-finite part is dense and compact-stable.
Admissibility forces it to contain every finite orbit vector.
The resulting algebraic quotient inherits the complex compact action.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

open Analysis MeasureTheory
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {d : S.CoverData} {n : ℤ} {π : S.G →* (E →L[ℂ] E)}
  {ρ : S.G →* (F →L[ℂ] F)} {N : HC (cover S.space S.sig.kind n) X}
  {i : X →ₗ[ℂ] E}
  (hi : RealizesFinite d π N i) (u : SmoothModerate S π) (v : CasselmanWallach d ρ)
  (f : E →L[ℂ] F) (ho : Function.Surjective f) (he : ∀ g x, f (π g x) = ρ g (f x))

include hi u v ho he

theorem finite_projection_range :
    LinearMap.range (f.toLinearMap.comp i) = FinitePart S ρ := by
  have := v.poly
  have := v.separated
  have := v.count
  have : BaireSpace F := baire_of_complete v.complete
  have hp : LinearMap.range (f.toLinearMap.comp i) ≤ FinitePart S ρ := by
    rintro _ ⟨x,rfl⟩
    have h : FiniteOrbit S.native.K.subtype π (i x) :=
      show i x ∈ FinitePart S π by rw [← hi.image]; exact LinearMap.mem_range_self i x
    exact h.map f he
  refine le_antisymm hp ?_
  have hd : Dense (LinearMap.range (f.toLinearMap.comp i) : Set F) := by
    apply (ho.denseRange.dense_image f.continuous u.compact_dense).mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := (show x ∈ LinearMap.range i by rw [hi.image]; exact hx)
    exact LinearMap.mem_range_self (f.toLinearMap.comp i) y
  intro y hy
  refine finite_mem_of_dense (fun z ↦ (v.strong z).comp continuous_subtypeVal)
    v.admissible hd ?_ (fun _ hx ↦ hp hx) hy
  rintro k _ ⟨x,rfl⟩
  refine ⟨N.K (ClassicalLift.compactLift d.standard.line k) x,?_⟩
  change f (i _) = ρ k.val (f (i x))
  rw [hi.compact,he]

theorem finite_projection (ht : ClassicalCover (cover S.space S.sig.kind n))
    (hl : N.FiniteLength) :
    ∃ R : HC (cover S.space S.sig.kind n) (FinitePart S ρ),
      R.FiniteLength ∧ RealizesFinite d ρ R (FinitePart S ρ).subtype ∧
      ∃! q : X →ₗ[ℂ] FinitePart S ρ,
        N.Respects R q ∧ Function.Surjective q ∧ ∀ x, (q x).val = f (i x) := by
  have := v.poly
  have := v.separated
  have := separating (X := F)
  obtain ⟨B,_⟩ := v.length
  obtain ⟨D,hD⟩ := hi.derivative
  have hc (k : S.native.K) (x : X) :
      f (i (N.K (ClassicalLift.compactLift d.standard.line k) x)) = ρ k.val (f (i x)) := by
    rw [hi.compact,he]
  have hd (a : Coordinate S.V) (x : X) :
      f (i (N.D (HC.direction S.space a) x)) = B.act a (f (i x)) := by
    rw [hD,D.intertwines_act f he B]
  obtain ⟨R,hr,hj,q,hq,hq',h⟩ := finite_image d ht
    (finite_projection_range hi u v f ho he) hc B hd hl
  refine ⟨R,hr,hj,q,⟨hq,hq',h⟩,?_⟩
  intro p hp
  exact LinearMap.ext fun x ↦ Subtype.ext ((hp.2.2 x).trans (h x).symm)

end BMSZ.AC
