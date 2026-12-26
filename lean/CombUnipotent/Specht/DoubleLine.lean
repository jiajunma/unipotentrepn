import CombUnipotent.Specht.DoubleFixed

/-! # An explicit cyclic test vector for the row stabilizer line -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

open LinearMap

def color (s : Frames n) (b : Bool) : Fin n → Fin (P.colLen 0) :=
  fun i ↦ rowWord t (s (i,b)).1

def coord (s : Frames n) (b : Bool) : Module.Dual ℂ (Specht t) where
  toFun x := x.val (color t s b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_one (b : Bool) : coord t 1 b (generator t) = 1 :=
  polytabloid_rowWord t

theorem coord_change (s : Frames n) (p q : Perm (Fin n)) (b : Bool) (x : Specht t) :
    coord t (s * both p q) b x =
      coord t s b (spechtRep t (if b then q else p) x) := by
  cases b <;> rfl

variable {t} (M : Metric (spechtRep t))

def tensor (s : Frames n) : Module.End ℂ (Specht t) :=
  (coord t s false).smulRight ((M.B.toDual M.nd).symm (coord t s true))

theorem pairing_tensor (s : Frames n) (x y : Specht t) :
    M.B (tensor M s x) y = coord t s false x * coord t s true y := by
  rw [tensor,LinearMap.smulRight_apply,map_smul,LinearMap.smul_apply,
    ← LinearMap.BilinForm.toDual_def M.nd,LinearEquiv.apply_symm_apply]
  rfl

def witness : Fibre t := by
  refine ⟨tensor M,fun s p q ↦ ?_⟩
  apply M.ext
  intro x y
  rw [comp_apply,comp_apply,M.move,pairing_tensor,pairing_tensor,
    coord_change,coord_change]
  change _ * coord t s true (spechtRep t q (spechtRep t q⁻¹ y)) = _
  rw [rep_cancel]
  rfl

theorem witness_fixed : witness M ∈ rowFixed t := by
  intro s w h
  have he (b : Bool) : color t s b = color t w b := funext fun i ↦ Fin.ext (h (i,b))
  have hc (b : Bool) : coord t s b = coord t w b := by
    apply LinearMap.ext
    intro x
    change x.val (color t s b) = x.val (color t w b)
    rw [he]
  change tensor M s = tensor M w
  rw [tensor,tensor,hc,hc]

theorem witness_one : coeff M 1 (witness M) = 1 := by
  change M.B (tensor M 1 (generator t)) (generator t) = 1
  rw [pairing_tensor,coord_one,coord_one,one_mul]

local instance fibreAddGroup (t : Tableau n P) : AddCommGroup (Fibre t) :=
  Module.addCommMonoidToAddCommGroup ℂ

def rowEquiv : rowFixed t ≃ₗ[ℂ] ℂ where
  toFun F := coeff M 1 F.val
  invFun a := ⟨a • witness M,(rowFixed t).smul_mem a (witness_fixed M)⟩
  map_add' F G := map_add _ _ _
  map_smul' a F := map_smul _ _ _
  right_inv a := (map_smul _ a _).trans (by rw [witness_one]; exact mul_one _)
  left_inv F := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine detect M (F := coeff M 1 F.val • witness M - F.val)
      ((rowFixed t).sub_mem ((rowFixed t).smul_mem _ (witness_fixed M)) F.prop) ?_
    rw [map_sub,map_smul,witness_one,smul_eq_mul,mul_one,sub_self]

theorem row_dimension (t : Tableau n P) : Module.finrank ℂ (rowFixed t) = 1 := by
  let := specht_irreducible t
  obtain ⟨D⟩ := symmetric_metric (spechtRep t)
  exact (rowEquiv D).finrank_eq.trans (Module.finrank_self ℂ)

end BMSZ.Counting.Diagonal
