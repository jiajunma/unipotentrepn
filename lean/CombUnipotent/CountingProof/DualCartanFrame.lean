import CombUnipotent.CountingProof.CartanPaired
import CombUnipotent.CountingProof.DualClassical
import CombUnipotent.CountingProof.DualTriple

/-! # Cartan frames in the actual standard representation

The indices of an integral diagonal are determined by the dual
family. Before choosing an orientation both components of the even
orthogonal frame space are allowed.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V}

def residualDim : Family → ℕ
  | .classical .C | .classical .Cstar => 1
  | _ => 0

def gramSign (f : Family) : ℂ := if isOrthogonal f then 1 else -1

theorem linear_dim (h : formKind f = .linear) : dimension n f = n := by
  cases f with
  | classical a => cases a <;> contradiction
  | _ => rfl

theorem paired_dim (h : formKind f ≠ .linear) :
    dimension n f = 2*n + residualDim f ∧ residualDim f ≤ 1 ∧
      (residualDim f ≠ 0 → formKind f = .orthogonal) := by
  cases f with
  | classical a => cases a <;> simp [dimension, residualDim, formKind]
  | _ => exact (h rfl).elim

/-- A basis for the standard torus, before the type D orientation is fixed. -/
inductive CartanFrame (D : Model n f V)
  | linear (h : formKind f = .linear) (b : Basis (Fin n) ℂ V)
  | paired (h : formKind f ≠ .linear) (b : Basis (Paired n (residualDim f)) ℂ V)
      (gram : ∀ i j, D.B (b i) (b j) = standardGram (gramSign f) i j)

/-- Coordinates in a frame, with a common scalar for the neutral half. -/
def CartanFrame.Diagonal (F : CartanFrame D) (H : Module.End ℂ V)
    (s : ℂ) (z : Fin n → ℤ) : Prop :=
  match F with
  | .linear _ b => ∀ i, H (b i) = (s * (z i : ℂ)) • b i
  | .paired _ b _ => ∀ i, H (b i) = (s * (pairedWeight z i : ℂ)) • b i

theorem cartan_frame_exists {ι : Type*} [Fintype ι] (H : lie D)
    (b : Basis ι ℂ V) (w : ι → ℤ) (hb : ∀ i, H.val (b i) = (w i : ℂ) • b i) :
    ∃ (F : CartanFrame D) (z : Fin n → ℤ), F.Diagonal H.val 1 z := by
  by_cases hl : formKind f = .linear
  · have hd : Fintype.card ι = n :=
      (finrank_eq_card_basis b).symm.trans (D.size.trans (linear_dim hl))
    let e := Fintype.equivFinOfCardEq hd
    refine ⟨.linear hl (b.reindex e), w ∘ e.symm, ?_⟩
    intro i
    rw [Basis.reindex_apply, hb, one_mul, Function.comp_apply]
  obtain ⟨C, hC⟩ := classical_realization D hl
  have hs : C.B.IsSkewAdjoint H.val := by
    rw [hC.form]
    exact (mem_lie D H.val).mp H.property
  obtain ⟨he, hd, ho⟩ := paired_dim (n := n) hl
  obtain ⟨c, z, hz⟩ := skew_reindex (D.size.trans he) hd hs C.nondegenerate b w hb
  have hc : ∀ x y, C.B (H.val x) y = - C.B x (H.val y) := by
    intro x y
    rw [← map_neg]
    exact hs x y
  obtain ⟨a, ha, h⟩ := transfer_paired C C.ε_sq
    (fun hr ↦ hC.orthogonal_iff.mpr (ho hr)) H.val hc c z hz
  have hg (i j : Paired n (residualDim f)) :
      D.B (a i) (a j) = standardGram (gramSign f) i j := by
    rw [← hC.form, h, hC.sign]
    rfl
  refine ⟨.paired hl a hg, z, ?_⟩
  intro i
  rw [ha, one_mul]

theorem CartanFrame.scale {F : CartanFrame D} {X : Module.End ℂ V} {z : Fin n → ℤ}
    (h : F.Diagonal X 1 z) (s : ℂ) : F.Diagonal (s • X) s z := by
  cases F <;> simp only [Diagonal, one_mul] at h ⊢ <;>
    intro i <;> rw [LinearMap.smul_apply, h, smul_smul]

theorem neutral_frame (A : Triple D) {xs : DualPart} (h : Rows A.E xs) :
    ∃ (F : CartanFrame D) (z : Fin n → ℤ),
      F.Diagonal A.H.val 1 z ∧ F.Diagonal ((2 : ℂ)⁻¹ • A.H.val) (2 : ℂ)⁻¹ z := by
  obtain ⟨b, hb⟩ := rows_basis A h
  obtain ⟨F, z, hz⟩ := cartan_frame_exists A.H b Diagonal.stringWeight hb
  exact ⟨F, z, hz, CartanFrame.scale hz _⟩

end BMSZ.Counting.DualGroup
