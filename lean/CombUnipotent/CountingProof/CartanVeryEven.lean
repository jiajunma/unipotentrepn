import CombUnipotent.CountingProof.CartanConjugacy
import CombUnipotent.CountingProof.CartanStabilizer
import CombUnipotent.CountingProof.StringParity

/-! # Separating very even half-neutral representatives

An even row has no zero neutral weight. Consequently the parity of
a matching cannot change, even if some weights have multiplicity.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots SignedPerm
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model n f V} {X Y : lie D}

open BMSZ.Orbit

theorem flip_not_conjugate {x : Fin n → ℤ} (hn : ∀ i, x i ≠ 0) (k : Fin n) :
    ¬Roots.Conjugate .D x (flipWeight k x) := by
  have hf : Sends (SignedPerm.flip k) x (flipWeight k x) := by
    intro i
    by_cases h : i = k <;> simp [SignedPerm.flip, flipWeight, h]
  rintro ⟨g, hg, he⟩
  have h : g⁻¹ * SignedPerm.flip k ∈ BMSZ.Counting.Paired.stabilizer x := he.inv.mul hf
  have hs := mem_even.mp (BMSZ.Counting.Paired.stabilizer_even hn h)
  have hp : parity g = 1 := hg
  rw [map_mul, map_inv, hp, parity_flip] at hs
  norm_num at hs

theorem even_rows_injective {xs : DualPart} (A : Triple D) (hr : Rows A.E xs)
    (he : ∀ d ∈ xs, d % 2 = 0) : Function.Injective A.H.val := by
  obtain ⟨u, hu⟩ := Neutral.neutral_coordinates (operators A) hr.sorted hr.columns
  have hz := (coset_rows_iff hr.sorted hr.positive (by decide : 0 < 2)).mpr he
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply u.injective
  rw [map_zero]
  funext c
  have hw : Diagonal.stringWeight c ≠ 0 := by
    have h := hz c
    omega
  have hc : (Diagonal.stringWeight c : ℂ) ≠ 0 := by exact_mod_cast hw
  have h := hu v c
  change u (A.H.val v) c = _ at h
  rw [hv, map_zero, Pi.zero_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hc

theorem very_even_separate {xs : DualPart} (A A' : Triple D)
    (hr : Rows A.E xs) (he : ∀ d ∈ xs, d % 2 = 0)
    (ho : formKind f = .orthogonal) (hd : residualDim f = 0)
    {a b : Basis (Paired n 0) ℂ V} {v : Fin (2*n) → V}
    (ha : OrientedBasis D v a) (hb : OrientedBasis D v b) (x : Fin n → ℤ) (k : Fin n)
    (hx : ∀ i, A.H.val (a i) = (pairedWeight x i : ℂ) • a i)
    (hy : ∀ i, A'.H.val (b i) = (pairedWeight (flipWeight k x) i : ℂ) • b i) :
    ¬Conjugate ((2 : ℂ)⁻¹ • A.H) ((2 : ℂ)⁻¹ • A'.H) := by
  have hn (i : Fin n) : x i ≠ 0 := by
    intro h
    let j : Paired n 0 := .inl (.inl i)
    apply a.ne_zero j
    apply even_rows_injective A hr he
    have hw : pairedWeight x j = x i := rfl
    rw [hx, hw, h, Int.cast_zero, zero_smul, map_zero]
  have ht : ambient f = .D := by
    cases f with
    | classical s => cases s <;> first | rfl | contradiction
    | _ => contradiction
  rw [conjugate_smul_iff (by norm_num : (2 : ℂ)⁻¹ ≠ 0),
    oriented_conjugate_iff (X := A.H) (Y := A'.H) ho hd ha hb x _ hx hy, ht]
  exact flip_not_conjugate hn k

end BMSZ.Counting.DualGroup
