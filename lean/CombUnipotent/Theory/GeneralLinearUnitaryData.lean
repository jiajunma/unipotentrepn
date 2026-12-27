import CombUnipotent.Theory.GeneralLinearUnitaryCharacter
import CombUnipotent.Theory.TypeAProof
import Mathlib.Analysis.Quaternion

/-! # The factors and inducing characters of Counting, §2.4 -/

noncomputable section

namespace BMSZ.Theory.GLUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open GoodUnitary (Slots)
open Matrix TypeA

variable {xs : DualPart} {hs : xs.SortedGE}

/-- If the packet is empty because of an odd row, use one block just to
name the ambient quaternionic group of the correct dimension. -/
def quaternionBlocks (xs : DualPart) : DualPart :=
  if ∀ x ∈ xs, x % 2 = 0 then xs.map (· / 2) else [xs.sum / 2]

theorem quaternionBlocks_eq (p : AH (diagram xs hs)) :
    quaternionBlocks xs = xs.map (· / 2) :=
  ite_eq_left ((even_rows hs).mp ((quaternionic_iff _).mp ⟨p⟩))

theorem quaternion_rank (xs : DualPart) :
    Fintype.card (Slots (quaternionBlocks xs)) = xs.sum / 2 := by
  rw [GoodUnitary.rank,quaternionBlocks]
  split
  · next h =>
    have aux (l : List ℕ) (he : ∀ x ∈ l, x%2 = 0) : 2 * (l.map (· / 2)).sum = l.sum := by
      induction l with
      | nil => simp
      | cons x l ih =>
        have := he x List.mem_cons_self
        rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,
          ih (fun k hk ↦ he k (List.mem_cons_of_mem _ hk))]
        omega
    have := aux xs h
    omega
  · simp

/-- The groups are GL_n(R) and GL_{n/2}(H), respectively. -/
def Group : Bool → DualPart → Type
  | false, xs => GL (Slots xs) ℝ
  | true, xs => GL (Slots (quaternionBlocks xs)) (Quaternion ℝ)

instance (q : Bool) (xs : DualPart) : _root_.Group (Group q xs) := by
  cases q <;> unfold Group <;> infer_instance

instance (q : Bool) (xs : DualPart) : TopologicalSpace (Group q xs) := by
  cases q <;> unfold Group <;> infer_instance

def parabolic (q : Bool) (xs : DualPart) : Subgroup (Group q xs) :=
  match q with
  | false => standard xs ℝ
  | true => standard (quaternionBlocks xs) (Quaternion ℝ)

theorem block_continuous {K : Type} [DivisionRing K] [TopologicalSpace K]
    (b : DualPart) (i : Fin b.length) : Continuous (block b K i) := by
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun g : standard b K ↦ g.val) := continuous_subtypeVal
  obtain ⟨hv,hi⟩ := Units.continuous_iff.mp hc
  exact ⟨continuous_matrix (fun j k ↦ hv.matrix_elem ⟨i,j⟩ ⟨i,k⟩),
    continuous_matrix (fun j k ↦ hi.matrix_elem ⟨i,j⟩ ⟨i,k⟩)⟩

/-- A column ending in d selects sgn(det) on precisely that Levi block. -/
def realCharacter (p : AR (diagram xs hs)) : standard xs ℝ →* ℂ where
  toFun g := ∏ i : Fin xs.length, if p.sign i then signDet _ (block xs ℝ i g) else 1
  map_one' := by simp
  map_mul' g h := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp

theorem realCharacter_apply (p : AR (diagram xs hs)) (g : standard xs ℝ) :
    realCharacter p g = ∏ i : Fin xs.length,
      if p.val.paint (xs.get i - 1) i = .d then signDet _ (block xs ℝ i g) else 1 := by
  unfold realCharacter
  simp only [MonoidHom.coe_mk,OneHom.coe_mk,AR.sign,column_diagram,decide_eq_true_eq]
  apply Finset.prod_congr rfl
  intro i _
  simp [List.getD_eq_getElem?_getD]

theorem realCharacter_continuous (p : AR (diagram xs hs)) :
    Continuous (realCharacter p) := by
  refine continuous_finsetProd (f := fun (i : Fin xs.length) (g : standard xs ℝ) ↦
    if p.sign i then signDet _ (block xs ℝ i g) else 1) Finset.univ ?_
  intro i _
  by_cases h : p.sign i
  · simp only [h,ite_true]
    exact signDet_continuous.comp (block_continuous (K := ℝ) xs i)
  · simp only [h]
    exact continuous_const

theorem realCharacter_sq (p : AR (diagram xs hs)) (g : standard xs ℝ) :
    realCharacter p g ^ 2 = 1 := by
  change (∏ i : Fin xs.length, if p.sign i then signDet _ (block xs ℝ i g) else 1) ^ 2 = 1
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact sq_eq_one_iff.mpr (signDet_cases _)
  · simp

def inducing (q : Bool) (p : A.Paint q (diagram xs hs)) : parabolic q xs →* ℂ := by
  cases q
  · exact realCharacter p
  · exact 1

theorem inducing_continuous (q : Bool) (p : A.Paint q (diagram xs hs)) :
    Continuous (inducing q p) := by
  cases q
  · exact realCharacter_continuous p
  · exact continuous_const

theorem inducing_sq (q : Bool) (p : A.Paint q (diagram xs hs)) (g : parabolic q xs) :
    inducing q p g ^ 2 = 1 := by
  cases q
  · exact realCharacter_sq p g
  · exact one_pow 2

theorem inducing_norm (q : Bool) (p : A.Paint q (diagram xs hs)) (g : parabolic q xs) :
    Complex.normSq (inducing q p g) = 1 := by
  rcases sq_eq_one_iff.mp (inducing_sq q p g) with h|h <;> simp [h]

end BMSZ.Theory.GLUnitary
