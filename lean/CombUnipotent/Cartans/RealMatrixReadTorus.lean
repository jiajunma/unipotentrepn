import CombUnipotent.Cartans.RealMatrixPosition

/-! # Reading real diagonal coordinates directly from a Cartan centralizer -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

variable {I J : Type} [Fintype I] [Fintype J] {D : FormData I} {E : FormData J}
  {S : Set (Vec I)} {T : Set (Vec J)}

namespace Position
variable {Z : Type} [Monoid Z]

structure Diagonalization (a : Position C H D S) (Z : Type) [Monoid Z] where
  weight : Z →* Vec I
  injective : Function.Injective weight
  image : Set.range weight = S

variable {a : Position C H D S} {b : Position C K E T}
namespace Diagonalization
variable (d : Diagonalization a Z)

theorem value (g : H) : ∃ z : Z, ∀ x, a.P.map (g.val x) = scales (d.weight z) (a.P.map x) := by
  obtain ⟨u,hu,hg⟩ := a.forward _ g.property
  rw [← d.image] at hu
  obtain ⟨z,rfl⟩ := hu
  exact ⟨z,hg⟩

def read (g : H) : Z := (d.value g).choose

theorem formula (g : H) (x : V) :
    a.P.map (g.val x) = scales (d.weight (d.read g)) (a.P.map x) :=
  (d.value g).choose_spec x

theorem unique {g : H} {z : Z} (hg : ∀ x, a.P.map (g.val x) = scales (d.weight z) (a.P.map x)) :
    d.read g = z := by
  apply d.injective
  obtain ⟨x,hx⟩ := a.P.map.surjective 1
  have he := (d.formula g x).symm.trans (hg x)
  funext i
  simpa only [hx,scales,Pi.one_apply,one_mul] using congrFun he i

def torus : H ≃* Z := by
  have hi : Function.Injective d.read := by
    intro g h he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply a.P.map.injective
    rw [d.formula,d.formula,he]
  have hs : Function.Surjective d.read := by
    intro z
    obtain ⟨g,hg,he⟩ := a.back (d.weight z) ((Set.ext_iff.mp d.image _).mp ⟨z,rfl⟩)
    exact ⟨⟨g,hg⟩,d.unique he⟩
  refine { Equiv.ofBijective d.read ⟨hi,hs⟩ with map_mul' := ?_ }
  intro g h
  apply d.unique
  intro x
  change a.P.map (g.val (h.val x)) = scales (d.weight (d.read g * d.read h)) (a.P.map x)
  rw [d.formula,d.formula,map_mul]
  funext i
  simp only [scales,Pi.mul_apply]
  ring

theorem torus_apply (g : H) (x : V) :
    a.P.map (g.val x) = scales (d.weight (d.torus g)) (a.P.map x) :=
  d.formula g x

theorem transport (d' : Diagonalization b Z) (f : V ≃ₗ[ℂ] V) (h : H) (k : K) :
    (∀ x, f (h.val x) = k.val (f x)) ↔
    ∀ y, scales (d'.weight (d'.torus k)) (a.through b f y) =
      a.through b f (scales (d.weight (d.torus h)) y) := by
  constructor
  · intro hm y
    obtain ⟨x,rfl⟩ := a.P.map.surjective y
    rw [← d.torus_apply,through_map,through_map,hm,d'.torus_apply]
  · intro hm x
    apply b.P.map.injective
    have he := hm (a.P.map x)
    rw [← d.torus_apply,through_map,through_map,← d'.torus_apply] at he
    exact he.symm
end Diagonalization
end Position

end BMSZ.Counting.RealMatrix.Regular
