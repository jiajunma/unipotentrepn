import CombUnipotent.Howe.SmoothCoordinates
import CombUnipotent.Howe.BalancedModules
import CombUnipotent.Howe.IdentifiedQuotient

/-!
# The image module on the actual compact-finite vectors

The real compact and infinitesimal intertwinings suffice for descent.
Both sheets of the complex covering group are used in kernel stability.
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

variable {σ : S.G →* (E →L[ℂ] E)} {n : ℤ}
  {T : HC (cover S.space S.sig.kind n) X} {L : X →ₗ[ℂ] E}

def finiteMap (L : X →ₗ[ℂ] E) (hi : LinearMap.range L = FinitePart S σ) :
    X →ₗ[ℂ] FinitePart S σ :=
  L.codRestrict _ fun x ↦ hi ▸ LinearMap.mem_range_self L x

theorem finiteMap_onto (hi : LinearMap.range L = FinitePart S σ) :
    Function.Surjective (finiteMap L hi) := by
  intro y
  obtain ⟨x,hx⟩ := (show y.val ∈ LinearMap.range L by rw [hi]; exact y.prop)
  exact ⟨x,Subtype.ext hx⟩

variable (d : S.CoverData) (ht : ClassicalCover (cover S.space S.sig.kind n))
    (hi : LinearMap.range L = FinitePart S σ)
    (hc : ∀ k : S.native.K, ∀ x, L (T.K (ClassicalLift.compactLift d.standard.line k) x) =
      σ k.val (L x))
    (D : Differential (S.native.paths d.finite) σ)
    (hd : ∀ u x, L (T.D (HC.direction S.space u) x) = D.act u (L x))

include ht hi hc hd

theorem finiteMap_kernel : T.Invariant (finiteMap L hi).ker := by
  apply T.stable_directions ht.sheets
  · intro g x hx
    obtain ⟨k,hk⟩ := lift_onto d n g
    have hx' : L x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change L (T.K g.val x) = 0
    rw [← hk,hc,hx',map_zero]
  · intro u x hx
    have hx' : L x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change L (T.D (HC.direction S.space u) x) = 0
    rw [hd,hx',map_zero]

theorem finite_image (hl : T.FiniteLength) :
    ∃ N : HC (cover S.space S.sig.kind n) (FinitePart S σ),
      N.FiniteLength ∧ RealizesFinite d σ N (FinitePart S σ).subtype ∧
      ∃ q : X →ₗ[ℂ] FinitePart S σ,
        T.Respects N q ∧ Function.Surjective q ∧ ∀ x, (q x).val = L x := by
  have ho := finiteMap_onto hi
  obtain ⟨N,hn,_⟩ := T.image_action _ ho (finiteMap_kernel d ht hi hc D hd)
  refine ⟨N,hn.of_surjective ho hl,?_,finiteMap L hi,hn,ho,fun x ↦ rfl⟩
  refine ⟨Submodule.subtype_injective _,Submodule.range_subtype _,?_,D,?_⟩
  · intro k y
    obtain ⟨x,rfl⟩ := ho y
    rw [← hn.compact]
    exact hc k x
  · intro u y
    obtain ⟨x,rfl⟩ := ho y
    rw [← hn.lie]
    exact hd u x

end BMSZ.AC
