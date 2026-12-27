import CombUnipotent.Cartans.RealParameterContinuation

/-! # Functoriality of (3.1), and equivariance of restriction to a subcoset -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.System
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {L M V U W H : Type} [AddCommGroup L] [AddCommGroup M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [Group W] [Group H]
  (P : System L V) (Q : System L U)

/-- A module map on coefficient spaces as in equation (3.2). -/
structure Morphism where
  map : V →ₗ[ℂ] U
  block (ν : L) : Set.MapsTo map (P.block ν) (Q.block ν)
  lift : Q.F → P.F
  weights (f : Q.F) : P.weights (lift f) = Q.weights f
  comm (f : Q.F) (v : V) : Q.tensor f (map v) = map (P.tensor (lift f) v)

namespace Morphism
variable {P Q} (D : P.Morphism Q) {A : Coset W L}

def push : P.space →ₗ[ℂ] Q.space where
  toFun F := ⟨fun ν ↦ D.map (F.val ν), by
    constructor
    · exact fun ν ↦ D.block ν (F.property.1 ν)
    · intro f ν
      rw [D.comm, F.property.2, D.weights, map_multiset_sum, Multiset.map_map]
      rfl⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul _ _ _)

def intertwiner (R : P.Invariant A) (S : Q.Invariant A) :
    (continuation R).IntertwiningMap (continuation S) :=
  ⟨D.push, fun _ ↦ rfl⟩

theorem intertwiner_apply (R : P.Invariant A) (S : Q.Invariant A) (F : P.space) (ν : L) :
    (D.intertwiner R S F).val ν = D.map (F.val ν) := rfl

end Morphism

namespace Inclusion
variable {P} {Y : System M V} {a : L} {j : M →+ L} (D : P.Inclusion Y a j)
  {A : Coset W L} {B : Coset H M} (R : P.Invariant A) (S : Y.Invariant B)
  {φ : H →* W} (hf : ∀ g ν, A.act (φ g) (a + j ν) = a + j (B.act g ν))

include hf in
def intertwiner : Representation.IntertwiningMap ((continuation R).comp φ) (continuation S) :=
  ⟨map D.compatible, fun g ↦ by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext ν
    change F.val (A.act (φ g)⁻¹ (a + j ν)) = F.val (a + j (B.act g⁻¹ ν))
    rw [← map_inv, hf]⟩

variable {I : Type} [Finite I] (coroot : I → L →+ ℂ) (offset : I → ℂ)

include D hf in
theorem equivariant_restriction (root : I → M) (hp : ∀ i, coroot i (j (root i)) = 2)
    (hP : ∀ x, Coherent.Regular coroot offset x → Function.Bijective (P.evaluation x))
    (hY : ∀ x, Coherent.Regular coroot offset (a + j x) → Function.Bijective (Y.evaluation x)) :
    ∃ e : Representation.Equiv ((continuation R).comp φ) (continuation S),
      ∀ F μ, (e.toLinearEquiv F).val μ = F.val (a + j μ) := by
  let E := D.intertwiner R S hf
  exact ⟨E.ofBijective (D.lemma_4_4 coroot offset root hp hP hY), fun _ _ ↦ rfl⟩

end Inclusion

end BMSZ.Counting.RealTorus.Coherent.System
