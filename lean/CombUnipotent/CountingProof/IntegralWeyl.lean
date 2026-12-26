import CombUnipotent.CountingProof.IntegralRoots

/-! # The product of integral Weyl groups in (6.20)–(6.22) -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum

def integralW [DecidableEq I] (t : Dynkin) (x : I → ℤ) : Subgroup (SignedPerm I) :=
  Subgroup.closure {g | Integral t x g}

variable [Fintype I] [Fintype J]

def product (I J : Type) [Fintype I] [Fintype J] (s t : Dynkin) :
    Subgroup (SignedPerm (I ⊕ J)) := ((weyl I s).prod (weyl J t)).map blocks

theorem blocks_mem {s t : Dynkin} {g : SignedPerm I} {h : SignedPerm J} :
    blocks (g,h) ∈ product I J s t ↔ g ∈ weyl I s ∧ h ∈ weyl J t := by
  constructor
  · rintro ⟨z,hz,he⟩
    rwa [blocks_injective he] at hz
  · exact fun hp ↦ ⟨(g,h),hp,rfl⟩

variable [DecidableEq I] [DecidableEq J] {p q : ℕ} {x : I → ℤ} {y : J → ℤ}

theorem integral_uniform (t : Dynkin) (hx : Coset p x) :
    integralW t x = weyl I (effective t p) := by
  rw [← eq_6_10,integralW]
  exact congrArg Subgroup.closure (Set.ext (uniform t hx))

theorem integral_product (t : Dynkin) (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    integralW t (Sum.elim x y) = product I J (effective t p) (effective t q) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases (integral_split t hx hy hne g).mp hg with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩
    · exact blocks_mem.mpr ⟨ref_mem ((uniform t hx a).mp ha),(weyl _ _).one_mem⟩
    · exact blocks_mem.mpr ⟨(weyl _ _).one_mem,ref_mem ((uniform t hy b).mp hb)⟩
  let K := integralW t (Sum.elim x y)
  have hl : weyl I (effective t p) ≤ K.comap (left J) := by
    rw [← integral_uniform t hx]
    exact (Subgroup.closure_le _).mpr fun _ h ↦ Subgroup.subset_closure (to_left h)
  have hr : weyl J (effective t q) ≤ K.comap (right I) := by
    rw [← integral_uniform t hy]
    exact (Subgroup.closure_le _).mpr fun _ h ↦ Subgroup.subset_closure (to_right h)
  rintro _ ⟨⟨g,h⟩,hh,rfl⟩
  rw [blocks_eq]
  exact K.mul_mem (hl hh.1) (hr hh.2)

def ambient : Family → Dynkin
  | .classical .B => B
  | .classical .D | .classical .Dstar => D
  | .classical _ => C
  | _ => A

def badType : Family → Dynkin
  | .classical .C | .classical .Cstar => D
  | f => ambient f

def goodIntegral : Family → Dynkin
  | .classical .M => D
  | f => ambient f

theorem eq_6_20 (f : Family) (n : ℕ) :
    effective (ambient f) (goodBit n f) = badType f := by
  cases f with
  | classical s => cases s <;> rfl
  | _ => simp [effective,ambient,badType]

theorem eq_6_21 (f : Family) (n : ℕ) :
    effective (ambient f) (1-goodBit n f) = goodIntegral f := by
  cases f with
  | classical s => cases s <;> rfl
  | _ => simp [effective,ambient,goodIntegral]

/-- Equality inside signed permutations, in the same order of coordinates as (6.16). -/
theorem eq_6_22 (f : Family) (n : ℕ)
    (hx : Coset (goodBit n f) x) (hy : Coset (1-goodBit n f) y) :
    integralW (ambient f) (Sum.elim x y) = product I J (badType f) (goodIntegral f) := by
  rw [integral_product _ hx hy (by omega),eq_6_20,eq_6_21]

end BMSZ.Counting.Roots
