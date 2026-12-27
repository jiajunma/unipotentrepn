import CombUnipotent.Cartans.BCross
import CombUnipotent.Cartans.BImaginary
import CombUnipotent.Cartans.LocalRows

/-! # The stabilizer under the integral Weyl group in (4.5) and both sources in §8.1 -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans

variable {t u c d l s r : ℕ}

abbrev axes (t u c d l s r : ℕ) :=
  (letters (Fin t) (Fin u) (Fin c) (Fin d) (Fin l) (Fin s) (Fin r)).symm

abbrev Ambient (t u c d l s r : ℕ) :=
  IntegralWeyl (BadAxes (Fin t) (Fin c) (Fin d)) (GoodAxes (Fin u) (Fin l) (Fin s) (Fin r))

def standard (t u c d l s r : ℕ) : Frame (axes t u c d l s r) where
  chart := 1
  data := base (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)
  compatible := by
    rintro (((⟨i,b⟩|x)|y)|(((⟨j,b⟩|z)|a)|w)) <;> rfl

def badLine (t c d : ℕ) := lineOf (bad t c d) (inducing_inj .absent (.same false) (t,(),(c,d)))
def goodLine (u l s r : ℕ) := lineOf (good u l s r) (bSource_inj (u,(s,r),l))

def productLine (t u c d l s r : ℕ) : Line (Ambient t u c d l s r) :=
  (badLine t c d).prod (goodLine u l s r)

/-- Formula (4.6) uses the real Weyl element after conjugation by ξ. -/
theorem conjugation (x : Parts t u c d l s r) :
    Wreath.block (axes t u c d l s r) ((productLine t u c d l s r).incl x) =
      realIncl (includeFactors x) := by
  have he : Roots.blocks ((productLine t u c d l s r).incl x) =
      rename (axes t u c d l s r).symm (realIncl (includeFactors x)) :=
    (factors_embed x).symm
  change rename (axes t u c d l s r) (Roots.blocks _) = _
  rw [he]
  exact rename_symm (axes t u c d l s r).symm _

theorem fixes_standard (w : Ambient t u c d l s r) :
    w • (standard t u c d l s r).point = (standard t u c d l s r).point ↔
      ∃ x : Parts t u c d l s r, (productLine t u c d l s r).incl x = w := by
  rw [Frame.fixes_iff]
  simp only [standard,mul_one,one_mul]
  constructor
  · rintro ⟨g,hg,he⟩
    have hs : g ∈ MulAction.stabilizer _ _ := MulAction.mem_stabilizer_iff.mpr hg
    rw [← stabilizer] at hs
    obtain ⟨x,rfl⟩ := hs
    exact ⟨x,Wreath.block_inj _ ((conjugation x).trans he)⟩
  · rintro ⟨x,rfl⟩
    refine ⟨includeFactors x,?_,(conjugation x).symm⟩
    rw [← MulAction.mem_stabilizer_iff,← stabilizer]
    exact ⟨x,rfl⟩

/-- The full cross stabilizer, as a subgroup of the integral Weyl group. -/
theorem cross_stabilizer (t u c d l s r : ℕ) :
    MulAction.stabilizer (Ambient t u c d l s r) (standard t u c d l s r).point =
      (productLine t u c d l s r).incl.range := by
  ext w
  exact fixes_standard w

theorem cross_sign (x : Parts t u c d l s r) :
    ∃! g : Grouped (Fin t) (Fin u) (Fin c) (Fin d) (Fin l) (Fin s) (Fin r),
      realIncl g = Wreath.block (axes t u c d l s r) ((productLine t u c d l s r).incl x) ∧
      imaginary g = (productLine t u c d l s r).sign x := by
  rw [conjugation]
  exact ⟨includeFactors x,⟨rfl,imaginary_inducing x⟩,
    fun _ h ↦ realIncl_injective h.1⟩

end BMSZ.Counting.CartanB
