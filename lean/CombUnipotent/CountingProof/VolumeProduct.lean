import CombUnipotent.CountingProof.StandardProduct
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Orienting the product in Counting (6.23)

Concatenate the two ordered bases. The first factor has even dimension,
so the corrected top pairing is multiplicative. In D* the join is between
successive pairs of the list in (6.5).
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {s : Kind} {m n : ℕ}

def jointBasis (b : Basis (Fin m) ℂ V) (c : Basis (Fin n) ℂ W) :
    Basis (Fin (m + n)) ℂ (V × W) :=
  (b.prod c).reindex finSumFinEquiv

theorem joint_left (b : Basis (Fin m) ℂ V) (c : Basis (Fin n) ℂ W) (i : Fin m) :
    jointBasis b c (i.castAdd n) = (b i, 0) := by
  simp [jointBasis]

theorem joint_right (b : Basis (Fin m) ℂ V) (c : Basis (Fin n) ℂ W) (i : Fin n) :
    jointBasis b c (Fin.natAdd m i) = (0, c i) := by
  simp [jointBasis]

theorem PairedList.joint {J : V →ₗ⋆[ℂ] V} {K : W →ₗ⋆[ℂ] W}
    {b : Basis (Fin m) ℂ V} {c : Basis (Fin n) ℂ W}
    (h : PairedList J b) (k : PairedList K c) : PairedList (pairJ J K) (jointBasis b c) := by
  refine ⟨h.1.add k.1, fun i hi ↦ ?_⟩
  by_cases hl : 2 * i + 1 < m
  · obtain ⟨x, ha, hb⟩ := h.2 i hl
    refine ⟨(x, 0), ?_, ?_⟩
    · refine (joint_left b c ⟨2 * i, by omega⟩).trans ?_
      rw [ha]
      exact Prod.ext rfl (smul_zero _).symm
    · refine (joint_left b c ⟨2 * i + 1, hl⟩).trans ?_
      rw [hb]
      exact Prod.ext rfl (map_zero K).symm
  · obtain ⟨r, hr⟩ := h.1
    let j := i - r
    have hj : 2 * j + 1 < n := by omega
    obtain ⟨y, ha, hb⟩ := k.2 j hj
    have h₀ : (⟨2 * i, by omega⟩ : Fin (m+n)) =
        Fin.natAdd m (⟨2 * j, by omega⟩ : Fin n) := Fin.ext (by simp; omega)
    have h₁ : (⟨2 * i + 1, hi⟩ : Fin (m+n)) =
        Fin.natAdd m (⟨2 * j + 1, hj⟩ : Fin n) := Fin.ext (by simp; omega)
    refine ⟨(0, y), ?_, ?_⟩
    · rw [h₀, joint_right, ha]
      exact Prod.ext (smul_zero _).symm rfl
    · rw [h₁, joint_right, hb]
      exact Prod.ext (map_zero J).symm rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {A : FormSpace s V} {D : FormSpace s W}

theorem joint_gram (b : Basis (Fin m) ℂ V) (c : Basis (Fin n) ℂ W) :
    Orientation.gram (A.product D).space (jointBasis b c) =
      (Matrix.fromBlocks (Orientation.gram A.space b) 0 0
        (Orientation.gram D.space c)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  have hb (v w : V × W) :
      (A.product D).space.B v w = A.space.B v.1 w.1 + D.space.B v.2 w.2 := rfl
  cases i <;> cases j <;> simp [Orientation.gram, hb, joint_left, joint_right]

def Volume.product (b : Volume A m) (c : Volume D n) (he : Even m) :
    Volume (A.product D) (m+n) where
  basis := jointBasis b.basis c.basis
  unit := by
    rw [joint_gram, Orientation.split he, b.unit, c.unit, one_mul]
  paired hs := (b.paired hs).joint (c.paired hs)

def ClassicalData.product (X : ClassicalData s V) (Y : ClassicalData s W)
    (he : Even (finrank ℂ V)) : ClassicalData s (V × W) where
  toFormSpace := X.toFormSpace.product Y.toFormSpace
  orientation h := ⟨_, (X.orientation h).2.product (Y.orientation h).2
    (by rwa [← (X.orientation h).2.dimension])⟩

end BMSZ.Counting.Standard
