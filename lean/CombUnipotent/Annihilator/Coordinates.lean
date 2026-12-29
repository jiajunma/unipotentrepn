import CombUnipotent.Annihilator.InnerCentre
import CombUnipotent.Annihilator.Corner

/-!
# Coordinates of the central image in a tensor product of Harish-Chandra pairs

The source need only be simple as a pair. This point matters for a
disconnected compact subgroup.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module BMSZ.Theory TypeAPacket
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
    {X Y : HCModule S} {χ : Character D.U} {n : Type} [Fintype n] [DecidableEq n]
    {Δ : D.U →ₐ[ℂ] Matrix n n D.U}

/-- Tensoring the compact action with a finite matrix representation. -/
def TensorCompact (X Y : HCModule S) (e : Fibre.Tensor Δ X.M Y.M) : Prop :=
  ∀ k i, ∃ a : n → ℂ, ∀ v,
    e.e (Y.action k v) i = ∑ j, a j • X.action k (e.e v j)

namespace TensorCompact
variable {e : Fibre.Tensor Δ X.M Y.M}

theorem back (h : TensorCompact X Y e) (k : S.K.G) (i : n) :
    ∃ a : n → ℂ, ∀ v, X.action k (e.e v i) = ∑ j, a j • e.e (Y.action k v) j := by
  obtain ⟨a,ha⟩ := h k⁻¹ i
  refine ⟨a,fun v ↦ ?_⟩
  have hv := congrArg (X.action k) (ha (Y.action k v))
  simpa only [map_sum,map_smul,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,
    mul_inv_cancel,map_one,one_apply_eq_self] using hv

end TensorCompact

namespace Corner
variable (t : Corner Δ X.M χ) (e : Fibre.Tensor Δ X.M Y.M)
    (V : Submodule ℂ Y.M.V)

/-- Coordinates of translated vectors of V and their U(g)-span. -/
def coords (X Y : HCModule S) (t : Corner Δ X.M χ) (e : Fibre.Tensor Δ X.M Y.M)
    (V : Submodule ℂ Y.M.V) : Submodule ℂ X.M.V :=
  Submodule.span ℂ {x | ∃ r i v, v ∈ V ∧ X.M.d r (e.e (Y.M.d t.z.val v) i) = x}

theorem coords_mem (r : D.U) (i : n) {v : Y.M.V} (hv : v ∈ V) :
    X.M.d r (e.e (Y.M.d t.z.val v) i) ∈ coords X Y t e V :=
  Submodule.subset_span ⟨r,i,v,hv,rfl⟩

theorem coords_lie (r : D.U) : ∀ x ∈ coords X Y t e V, X.M.d r x ∈ coords X Y t e V := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,i,v,hv,rfl⟩ := h
    rw [← mul_apply_eq_comp,← map_mul]
    exact t.coords_mem e V _ i hv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul s _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem coords_compact (hk : TensorCompact X Y e)
    (hs : ∀ k (x : V), Y.action k x ∈ V) (k : S.K.G) :
    ∀ x ∈ coords X Y t e V, X.action k x ∈ coords X Y t e V := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,i,v,hv,rfl⟩ := h
    obtain ⟨b,hb⟩ := hk.back k i
    rw [X.compatible,hb,Y.central,map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (t.coords_mem e V _ j (hs k ⟨v,hv⟩))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h l => rw [map_add]; exact Submodule.add_mem _ h l
  | smul s _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem coords_full (h : X.Simple) (hk : TensorCompact X Y e)
    (hs : ∀ k (x : V), Y.action k x ∈ V)
    (hv : ∃ v ∈ V, Y.M.d t.z.val v ≠ 0) : coords X Y t e V = ⊤ := by
  refine (h.2 _ (t.coords_lie e V) (t.coords_compact e V hk hs)).resolve_left ?_
  intro he
  obtain ⟨v,hw,hv⟩ := hv
  apply hv
  apply e.e.injective
  rw [map_zero]
  ext i
  have hi := t.coords_mem e V 1 i hw
  rw [he,Submodule.mem_bot,map_one] at hi
  exact hi

end Corner

end BMSZ.Counting.Continuation.AV
