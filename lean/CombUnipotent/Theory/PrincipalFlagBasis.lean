import CombUnipotent.Theory.PrincipalFlagDiagonal

/-! # An adapted basis of the full defining representation -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}

abbrev Planes (n r : ℕ) := ((Coord n × Coord n) × Coord r)

/-- The same paired coordinates serve for the orthogonal and
symplectic groups. Only the pairing with the isotropic space is used. -/
structure Adapted (F : Frame C n) (r : ℕ) where
  u : Planes n r ≃ₗ[ℂ] V
  c : ℂ
  nonzero : c ≠ 0
  inl : ∀ x, F.inl x = u ((x,0),0)
  pair : ∀ x z, C.B (F.inl x) (u z) = c * (x ⬝ᵥ z.1.2)

def pack (e : Fin n ≃ Slots b) (r : ℕ) : Planes n r ≃ₗ[ℂ] (Index b r → ℂ) where
  toFun z := Sum.elim (fun i ↦ z.1.1 (e.symm i))
    (Sum.elim z.2 (fun i ↦ z.1.2 (e.symm i)))
  invFun f := ((fun i ↦ f (left (e i)),fun i ↦ f (right (e i))),fun j ↦ f (middle j))
  left_inv z := by simp [left,right,middle]
  right_inv f := by
    funext i
    rcases i with i|j|k <;> simp [left,right,middle]
  map_add' z w := by
    funext i
    rcases i with i|j|k <;> rfl
  map_smul' c z := by
    funext i
    rcases i with i|j|k <;> rfl

namespace Adapted
variable (A : Adapted F r) (e : Fin n ≃ Slots b)

def write : V ≃ₗ[ℂ] (Index b r → ℂ) := A.u.symm.trans (pack e r)

def basis : Module.Basis (Index b r) ℂ V := Module.Basis.ofEquivFun (A.write e)

theorem basis_apply (x : V) (j : Index b r) : (A.basis e).repr x j = A.write e x j :=
  Module.Basis.ofEquivFun_repr_apply _ _ _

theorem read_inl (x : Coord n) :
    A.write e (F.inl x) = pack e r ((x,0),0) := by
  rw [A.inl,write,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem write_basis (i j : Index b r) :
    A.write e (A.basis e i) j = if i = j then 1 else 0 := by
  rw [← basis_apply]
  exact (A.basis e).equivFun_self i j

theorem basis_left (i : Slots b) :
    A.basis e (left i) = F.inl (Pi.single (e.symm i) 1) := by
  apply (A.write e).injective
  rw [read_inl]
  funext j
  rw [write_basis]
  rcases j with j|j|j
  · change (if left (r:=r) i = left j then _ else _) = (Pi.single (e.symm i) 1 : Coord n) (e.symm j)
    simp [Pi.single_apply,left,Index,eq_comm]
  · exact ite_eq_right (by simp [left,Index])
  exact ite_eq_right (by simp [left,Index])

theorem pair_apply (x : Coord n) (v : V) :
    C.B (F.inl x) v = A.c * (x ⬝ᵥ fun i ↦ A.write e v (right (e i))) := by
  obtain ⟨z,rfl⟩ := A.u.surjective v
  rw [A.pair,write,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change A.c * _ = A.c * (x ⬝ᵥ fun i ↦ z.1.2 (e.symm (e i)))
  simp

end Adapted

end BMSZ.Theory.PrincipalFlag
