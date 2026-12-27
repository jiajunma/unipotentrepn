import CombUnipotent.Cartans.RealParameterRootAction

/-! # Equivariant restriction to the actual adjoint coset in Counting, Lemma 4.4 -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Roots
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

open RealTorus.Coherent.System
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {P : System (Indices xs s → ℤ) V} {Q : System (Adjoint xs s) V}
  {a : Indices xs s → ℤ} (R : P.Invariant (coset E))
  (Y : P.Inclusion Q a (rootInclusion s _))

def offset (b : Root s (Indices xs s)) : ℂ := coroot b (weight (goodHalf s) 0) / 2

theorem regular_iff (ν : Indices xs s → ℤ) :
    Regular coroot offset ν ↔ ∀ b : Root s (Indices xs s),
      coroot b (weight (goodHalf s) ν) ≠ 0 := by
  apply forall_congr'
  intro b
  have hw := weight_add (goodHalf s) 0 ν
  rw [zero_add] at hw
  rw [hw, map_add, map_nsmul, nsmul_eq_mul, offset]
  push_cast
  have he (x y : ℂ) : x / 2 + y = (x + 2 * y) / 2 := by ring
  rw [he, ne_eq, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℂ) ≠ 0)]

def IsRegular (ν : Indices xs s → ℤ) :=
  ∀ b : Root s (Indices xs s), coroot b (weight (goodHalf s) ν) ≠ 0

theorem common_regular (a : Indices xs s → ℤ) :
    ∃ μ : Adjoint xs s, IsRegular (a + μ.val) := by
  obtain ⟨μ,hμ⟩ := regular_exists a (rootInclusion s _) coroot offset root pairing
  exact ⟨μ,(regular_iff _).mp hμ⟩

include Y R

theorem sub_invariant : Q.Invariant (rootAction E a) where
  block g μ := by rw [Y.block, Y.block, ← root_equivariant, R.block]
  weights g f := by
    apply Multiset.map_injective (f := rootInclusion s _) Subtype.val_injective
    have h := R.weights (T.incl g) (Y.lift f)
    rw [Y.weights, Multiset.map_map] at h
    rw [Multiset.map_map]
    have he : (coset E).linear (T.incl g) ∘ rootInclusion s (Indices xs s) =
        rootInclusion s _ ∘ (rootAction E a).linear g :=
      funext fun x ↦ integral_linear E g x.val
    rwa [he] at h

theorem restriction_to_adjoint
    (hP : ∀ ν, IsRegular ν → Function.Bijective (P.evaluation ν))
    (hQ : ∀ μ, IsRegular (a+μ.val) → Function.Bijective (Q.evaluation μ)) :
    ∃ e : Representation.Equiv ((continuation R).comp T.incl)
        (continuation (sub_invariant E R Y)),
      ∀ F μ, (e.toLinearEquiv F).val μ = F.val (a+μ.val) :=
  Y.equivariant_restriction R (sub_invariant E R Y) (root_equivariant E a)
    coroot offset root pairing
    (fun x hx ↦ hP x ((regular_iff x).mp hx))
    (fun x hx ↦ hQ x ((regular_iff _).mp hx))

end BMSZ.Counting.RealTorus.Coherent.Signed
