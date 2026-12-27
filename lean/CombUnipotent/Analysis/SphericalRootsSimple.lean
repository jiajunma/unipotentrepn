import CombUnipotent.Analysis.SphericalRootsWeights

/-! # Simple restricted roots, coroots and their two multiplicities -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real

variable {R : Signature}

def point {r : ℕ} (i : Fin r) : Coord r := Pi.single i 1

def dual {r : ℕ} (ξ : Coord r →L[ℝ] ℝ) : Coord r := fun i ↦ ξ (point i)

theorem dual_half (R : Signature) : dual (half R) = height R := by
  funext i
  rw [dual,half_formula]
  simp [point,Pi.single_apply,height,mul_ite]

/-- Indivisible simple roots. For a reduced terminal root 2e its entire
multiplicity occupies the first block of the rank-one coordinates. -/
inductive Simple (R : Signature) where
  | edge (i j : Fin R.rank) (h : i.val + 1 = j.val)
  | fork (i j : Fin R.rank) (h : i.val + 1 = j.val) (last : j.val + 1 = R.rank)
      (hs : R.short = 0) (hl : R.long = 0)
  | short (i : Fin R.rank) (last : i.val + 1 = R.rank) (hs : 0 < R.short)
  | double (i : Fin R.rank) (last : i.val + 1 = R.rank) (hs : R.short = 0) (hl : 0 < R.long)

namespace Simple

def m : Simple R → ℕ
  | .edge .. | .fork .. => R.pair
  | .short .. => R.short
  | .double .. => R.long

def n : Simple R → ℕ
  | .short .. => R.long
  | _ => 0

def v : Simple R → Coord R.rank
  | .edge i j _ => point i - point j
  | .fork i j .. => point i + point j
  | .short i .. => (2:ℝ) • point i
  | .double i .. => point i

def α : Simple R → Coord R.rank →L[ℝ] ℝ
  | .edge i j _ => .proj i - .proj j
  | .fork i j .. => .proj i + .proj j
  | .short i .. => .proj i
  | .double i .. => (2:ℝ) • ContinuousLinearMap.proj i

variable (P : Simple R)

theorem m_pos : 0 < P.m := by
  have hp : 0 < R.pair := by unfold Signature.pair; cases R.kind <;> decide
  cases P <;> simp only [m] <;> assumption

theorem coroot : P.α P.v = 2 := by
  cases P with
  | edge i j h | fork i j h =>
    have hn : i ≠ j := fun e ↦ by rw [e] at h; omega
    norm_num [α,v,point,Pi.single_apply,hn,hn.symm]
  | short i | double i => norm_num [α,v,point]

theorem edge_value (i j : Fin R.rank) (h : i.val + 1 = j.val) :
    height R i - height R j = R.pair := by
  have he : (i.val:ℝ)+1=j.val := by exact_mod_cast h
  rw [height,height,← he,R.pair_eq]
  ring

theorem last_value (i : Fin R.rank) (h : i.val + 1 = R.rank) :
    height R i = R.short/2 + (R.long : ℝ) := by
  have he : (i.val:ℝ)+1=R.rank := by exact_mod_cast h
  rw [height_eq,← he]
  ring

theorem half_coroot : half R P.v = Shell.dim P.m P.n := by
  have ha (i : Fin R.rank) : half R (point i) = height R i := congrFun (dual_half R) i
  cases P with
  | edge i j h =>
    rw [v,map_sub,ha,ha,edge_value i j h]
    simp [Shell.dim,m,n]
  | fork i j h last hs hl =>
    have hh : height R j = 0 := by rw [last_value j last,hs,hl]; norm_num
    rw [v,map_add,ha,ha,hh,add_zero]
    simpa [hh,Shell.dim,m,n] using edge_value i j h
  | short i last =>
    rw [v,map_smul,ha,last_value i last,Shell.dim,m,n,smul_eq_mul]
    ring
  | double i last hs =>
    rw [v,ha,last_value i last,hs]
    simp [Shell.dim,m,n]

theorem dual_pos (ξ : Coord R.rank →L[ℝ] ℝ) :
    0 < P.α (dual ξ) ↔ 0 < ξ P.v := by
  cases P <;> simp [dual,α,v]

def reflect (t : Coord R.rank) : Coord R.rank := t - P.α t • P.v

theorem reflect_smul (t : Coord R.rank) (s : ℝ) :
    P.reflect (s • t) = s • P.reflect t := by
  rw [reflect,reflect,map_smul,smul_eq_mul,smul_sub,smul_smul]

theorem reflect_root (t : Coord R.rank) : P.α (P.reflect t) = -P.α t := by
  rw [reflect,map_sub,map_smul,smul_eq_mul,P.coroot]
  ring

theorem dual_reflect (ξ : Coord R.rank →L[ℝ] ℝ) :
    dual (ξ - (ξ P.v) • P.α) = P.reflect (dual ξ) := by
  funext j
  cases P <;> simp [dual,reflect,v,α,point,Pi.single_apply,eq_comm] <;> split_ifs <;> ring

end Simple
end BMSZ.Analysis.Positive.ClassicalRoots
