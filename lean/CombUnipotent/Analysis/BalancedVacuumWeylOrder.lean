import CombUnipotent.Analysis.BalancedVacuumWeylMatrix

/-! # From the real symmetrized Weyl formula to the compact Weyl formula -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Heisenberg
open Complex (I)
open Finset

variable {l : ℕ}

def symmetricProduct (P Q : Model l →L[ℂ] Model l) (u : Model l) : Model l :=
  P (Q u) + Q (P u)

def realEntry (T : PhaseMatrix l) (i j : Fin l) (u : Model l) : Model l :=
  (I / 8) •
    (T (i,true) (j,true) • symmetricProduct (position (axis i)) (momentum (axis j)) u +
     T (i,false) (j,true) • symmetricProduct (momentum (axis i)) (momentum (axis j)) u -
     T (i,true) (j,false) • symmetricProduct (position (axis i)) (position (axis j)) u -
     T (i,false) (j,false) • symmetricProduct (momentum (axis i)) (position (axis j)) u)

/-- The real-frame quadratic operator. It is defined on any phase
matrix, without a polarization or a compactness condition. -/
def realWeyl (T : PhaseMatrix l) (u : Model l) : Model l :=
  ∑ i, ∑ j, realEntry T i j u

private def complexEntry (T : PhaseMatrix l) (i j : Fin l) (u : Model l) : Model l :=
  (firstBlock T i j / 8) • symmetricProduct (annihilator (axis i)) (creation (axis j)) u

private theorem paired {T : PhaseMatrix l} (h : CompactBlocks T) (i j : Fin l) (u : Model l) :
    realEntry T i j u + realEntry T j i u = complexEntry T i j u + complexEntry T j i u := by
  have ha (i : Fin l) (v : Model l) :
      annihilator (axis i) v = position (axis i) v - I • momentum (axis i) v := rfl
  have hc (i : Fin l) (v : Model l) :
      creation (axis i) v = position (axis i) v + I • momentum (axis i) v := rfl
  simp only [realEntry,complexEntry,firstBlock,h.qp,h.pp,symmetricProduct,ha,hc,
    map_add,map_sub,map_smul]
  rw [h.skew (j,true) (i,true),h.skew (j,false) (i,true), h.qp]
  simp only [smul_add,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul]
  module

theorem CompactBlocks.realWeyl_eq {T : PhaseMatrix l} (h : CompactBlocks T) (u : Model l) :
    realWeyl T u = weyl (firstBlock T) u := by
  let f := fun i j ↦ realEntry T i j u
  let g := fun i j ↦ complexEntry T i j u
  have he : ∑ i, ∑ j, (f i j + f j i) = ∑ i, ∑ j, (g i j + g j i) :=
    sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ paired h i j u
  simp only [sum_add_distrib] at he
  rw [sum_comm (f := fun i j ↦ f j i),sum_comm (f := fun i j ↦ g j i)] at he
  have hx := congrArg (fun v : Model l ↦ (1/2:ℂ) • v) he
  change ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j
  exact (show ∀ v : Model l, (1/2:ℂ) • (v+v) = v from fun v ↦ by module) _ |>.symm.trans
    (hx.trans (by module))

end BMSZ.Analysis.Symplectic
