import CombUnipotent.Specht.CartanRestrictionD

/-! # The excess in the printed type D induction in Counting, Proposition 8.2

The corrected subgroup uses the full signed group on the c-block. Imposing evenness
on that block introduces one further character when the block is nonempty. We compare
the two restrictions on every finite-dimensional representation of the even group.
-/

noncomputable section

namespace BMSZ.Counting.Wreath.TypeD
open Representation Module SignedPerm
open scoped Classical

variable (t s r c d : ℕ)

/-- The signed permutation on the split coordinates with trivial component character. -/
def cProjection : Factors false t s r c d →* SignedPerm (Fin c) where
  toFun k := k.2.2.1.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evenness on the c-block alone, before the final restriction in Proposition 8.2. -/
abbrev cKernel := (even (Fin c)).comap (cProjection t s r c d)

/-- The printed group sits inside the corrected group as the kernel of c-block parity. -/
def printedEquiv : Factors true t s r c d ≃* cKernel t s r c d where
  toFun x :=
    ⟨(x.1, x.2.1, ⟨x.2.2.1.val, Subgroup.mem_top _⟩, x.2.2.2), x.2.2.1.prop⟩
  invFun y := (y.val.1, y.val.2.1, ⟨y.val.2.2.1.val, y.prop⟩, y.val.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem c_cut (hc : c ≠ 0) :
    Cut (cKernel t s r c d) (parity.comp (cProjection t s r c d)) := by
  let i := (⟨0, Nat.pos_of_ne_zero hc⟩ : Fin c)
  exact ⟨fun k ↦ parity_sq _, fun _ ↦ Iff.rfl,
    (1, 1, ⟨SignedPerm.flip i, Subgroup.mem_top _⟩, 1), parity_flip i⟩

theorem printed_mean (f : Factors false t s r c d → ℂ) :
    mean (fun x ↦ f (printedEquiv t s r c d x).val) =
      mean f + if c = 0 then 0 else mean (fun x ↦ parity (cProjection t s r c d x) * f x) := by
  refine (mean_equiv (printedEquiv t s r c d).toEquiv
    (h := fun x ↦ f x.val) (fun _ ↦ rfl)).trans ?_
  by_cases hc : c = 0
  · subst c
    rw [ite_eq_left rfl, add_zero]
    have he : cKernel t s r 0 d = ⊤ := by
      rw [cKernel, even_empty, Subgroup.comap_top]
    exact mean_equiv ((MulEquiv.subgroupCongr he).trans Subgroup.topEquiv).toEquiv (fun _ ↦ rfl)
  · rw [ite_eq_right hc]
    let := Fintype.ofFinite (Factors false t s r c d)
    let := Fintype.ofFinite (cKernel t s r c d)
    simp only [mean_eq]
    exact (c_cut t s r c d hc).averages f

/-- An independent statement in terms of the restricted induced modules and Hom spaces. -/
def cartanDiscrepancySpec : Prop :=
  ∀ (t s r c d : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (even (Coordinates t s r c d)) V),
    let ι := (even (Coordinates t s r c d)).subtype
    let χ := inducing false t s r c d
    let ε := parity.comp (cProjection t s r c d)
    finrank ℂ (ρ.IntertwiningMap
      ((ind (embed true t s r c d) (characterLine (inducing true t s r c d))).comp ι)) =
    finrank ℂ (ρ.IntertwiningMap ((ind (embed false t s r c d) (characterLine χ)).comp ι)) +
      if c = 0 then 0 else
        finrank ℂ (ρ.IntertwiningMap
          ((ind (embed false t s r c d) (characterLine (χ * ε))).comp ι))

/-- The excess is exactly the c-block sign twist. The test may be a split constituent. -/
theorem cartan_discrepancy {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (even (Coordinates t s r c d)) V) :
    restrictionTest (embed true t s r c d) (inducing true t s r c d) ρ =
      restrictionTest (embed false t s r c d) (inducing false t s r c d) ρ +
      if c = 0 then 0 else
        restrictionTest (embed false t s r c d)
          (inducing false t s r c d * parity.comp (cProjection t s r c d)) ρ := by
  let τ := coind (even (Coordinates t s r c d)).subtype ρ
  apply Nat.cast_injective (R := ℂ)
  simp only [restrictionTest_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, mean_mult]
  refine (printed_mean t s r c d
    (fun k ↦ τ.character (embed false t s r c d k) * inducing false t s r c d k⁻¹)).trans ?_
  refine congrArg (_ + ·) ?_
  split
  · rfl
  apply congrArg mean
  funext k
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, map_inv (cProjection t s r c d),
    Wreath.parity_inv]
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- When c is positive, both terms can be read on the actual Cartan stabilizer. -/
theorem printed_on_stabilizer (hc : 0 < c)
    (ρ : Representation ℂ (even (Coordinates t s r c d)) V) :
    let ι := intoCut (even _) (embed false t s r c d)
    let j := (stabilizer t s r c d).subtype
    let χ := inducing false t s r c d
    let ε := parity.comp (cProjection t s r c d)
    restrictionTest (embed true t s r c d) (inducing true t s r c d) ρ =
      inducedMultiplicity ι (χ.comp j) ρ + inducedMultiplicity ι ((χ * ε).comp j) ρ := by
  have ho := unpaired_odd t s r c d (by omega)
  rw [cartan_discrepancy, ite_eq_right hc.ne', one_coset _ _ _ ho, one_coset _ _ _ ho]

open Paired Roots in
/-- On the actual stabilizer an odd c-block can be balanced exactly when another
unpaired block is present. -/
theorem c_sign_trivial_iff (hc : 0 < c) :
    (parity.comp (cProjection t s r c d)).comp (stabilizer t s r c d).subtype = 1 ↔
      s + r + d = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨g, f, y, hy⟩ : ∃ (g : SignedPerm (Fin s)) (f : SignedPerm (Fin r))
        (y : SignedPerm (Fin d)), parity g * parity f * parity y = -1 := by
      by_cases hs : 0 < s
      · exact ⟨SignedPerm.flip ⟨0, hs⟩, 1, 1, by
          rw [parity_flip, map_one, map_one, mul_one, mul_one]⟩
      by_cases hr : 0 < r
      · exact ⟨1, SignedPerm.flip ⟨0, hr⟩, 1, by
          rw [parity_flip, map_one, map_one, one_mul, mul_one]⟩
      exact ⟨1, 1, SignedPerm.flip ⟨0, by omega⟩, by
        rw [parity_flip, map_one, map_one, one_mul, one_mul]⟩
    let i : Fin c := ⟨0, hc⟩
    let z : Factors false t s r c d :=
      (1, (g, f), ⟨SignedPerm.flip i, Subgroup.mem_top _⟩, ⟨y, Subgroup.mem_top _⟩)
    have hz : z ∈ stabilizer t s r c d := by
      change parity (embed false t s r c d z) = 1
      rw [show parity (embed false t s r c d z) = _ from
        embed_parity t s r c d g f (SignedPerm.flip i) y, parity_flip, neg_one_mul,
        mul_neg, hy, neg_neg]
    have hbad : parity (SignedPerm.flip i) = 1 := DFunLike.congr_fun h ⟨z, hz⟩
    rw [parity_flip] at hbad
    norm_num at hbad
  · intro h
    obtain ⟨rfl, rfl, rfl⟩ : s = 0 ∧ r = 0 ∧ d = 0 := by omega
    refine MonoidHom.ext fun k ↦ ?_
    have hz (g : SignedPerm (Fin 0)) : parity g = 1 := by
      rw [parity_apply, Fin.prod_univ_zero]
    have hk := k.prop
    change parity (blocks (k.val.1.val, blocks (blocks k.val.2.1,
      blocks (k.val.2.2.1.val, k.val.2.2.2.val)))) = 1 at hk
    rw [blocks_parity, mem_even.mp (H_le k.val.1.prop), one_mul, blocks_parity,
      blocks_parity, blocks_parity, hz, hz, hz, one_mul, one_mul, mul_one] at hk
    exact hk

/-- If only the c-block supplies an odd inversion, the printed term counts the
entire corrected summand twice, for every even-group representation. -/
theorem printed_twice (hc : 0 < c) (ρ : Representation ℂ (even (Coordinates t 0 0 c 0)) V) :
    restrictionTest (embed true t 0 0 c 0) (inducing true t 0 0 c 0) ρ =
      2 * restrictionTest (embed false t 0 0 c 0) (inducing false t 0 0 c 0) ρ := by
  have he := (c_sign_trivial_iff t 0 0 c 0 hc).mpr rfl
  have hχ :
      (inducing false t 0 0 c 0 * parity.comp (cProjection t 0 0 c 0)).comp
        (stabilizer t 0 0 c 0).subtype =
      (inducing false t 0 0 c 0).comp (stabilizer t 0 0 c 0).subtype := by
    refine MonoidHom.ext fun k ↦ ?_
    change inducing false t 0 0 c 0 k.val *
      ((parity.comp (cProjection t 0 0 c 0)).comp (stabilizer t 0 0 c 0).subtype) k =
        inducing false t 0 0 c 0 k.val
    rw [he, MonoidHom.one_apply, mul_one]
  rw [printed_on_stabilizer t 0 0 c 0 hc, cartan_one_coset _ _ _ _ _ (by omega), two_mul]
  rw [hχ]

end BMSZ.Counting.Wreath.TypeD
