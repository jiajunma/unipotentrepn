import CombUnipotent.Orbit.JordanDimension

/-! # Simultaneous extension along the chosen Jordan strings -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {U : Module.End ℂ W}

/-- The choices of the upper ends in the two spaces and an arbitrary
matching at each length. No Jordan basis is assumed. -/
structure Match (T : Module.End ℂ V) (U : Module.End ℂ W) where
  H : ℕ → Submodule ℂ V
  K : ℕ → Submodule ℂ W
  left : ∀ i, Head T i (H i)
  right : ∀ i, Head U i (K i)
  e : ∀ i, H i ≃ₗ[ℂ] K i

namespace Match
variable (D : Match T U) {m : ℕ}

def row (n i : ℕ) : D.H n →ₗ[ℂ] V × W :=
  ((T^i).domRestrict (D.H n)).prod
    (((U^i).domRestrict (D.K n)) ∘ₗ (D.e n).toLinearMap)

def chain (n : ℕ) := ⨆ i ∈ Finset.range (n+1), range (D.row n i)

def graph (m : ℕ) := ⨆ n ∈ Finset.range m, D.chain n

theorem mem {n i : ℕ} (hn : n < m) (hi : i ≤ n) (x : D.H n) :
    ((T^i) x,(U^i) (D.e n x)) ∈ D.graph m := by
  apply member_le (Finset.range m) D.chain (Finset.mem_range.mpr hn)
  apply member_le (Finset.range (n+1)) (fun i ↦ range (D.row n i)) (Finset.mem_range.mpr
    (Nat.lt_succ_iff.mpr hi))
  exact ⟨x,rfl⟩

theorem base {n : ℕ} (hn : n < m) (x : D.H n) :
    (x.val,(D.e n x).val) ∈ D.graph m := D.mem hn (Nat.zero_le _) x

theorem invariant (m : ℕ) : ∀ p ∈ D.graph m, (T p.1,U p.2) ∈ D.graph m := by
  change D.graph m ≤ (D.graph m).comap (T.prodMap U)
  refine iSup₂_le fun n hn ↦ iSup₂_le fun i hi ↦ ?_
  rintro _ ⟨x,rfl⟩
  change (T ((T^i) x),U ((U^i) (D.e n x))) ∈ D.graph m
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← pow_succ',← pow_succ']
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).lt_or_eq with h|rfl
  · exact D.mem (Finset.mem_range.mp hn) h x
  · rw [mem_ker.mp ((D.left _).le x.prop),mem_ker.mp ((D.right _).le (D.e _ x).prop)]
    exact (D.graph m).zero_mem

theorem left_onto (ht : T^m = 0) :
    Function.Surjective (FormGraph.left (D.graph m)) := by
  apply range_eq_top.mp
  apply spans D.left ht
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,D.invariant _ _ x.prop⟩,rfl⟩
  · intro n hn x hx
    exact ⟨⟨_,D.base hn ⟨x,hx⟩⟩,rfl⟩

theorem right_onto (hu : U^m = 0) :
    Function.Surjective (FormGraph.right (D.graph m)) := by
  apply range_eq_top.mp
  apply spans D.right hu
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,D.invariant _ _ x.prop⟩,rfl⟩
  · intro n hn x hx
    obtain ⟨y,hy⟩ := (D.e n).surjective ⟨x,hx⟩
    exact ⟨⟨_,D.base hn y⟩,congrArg Subtype.val hy⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem dim_chain (n : ℕ) :
    finrank ℂ (D.chain n) ≤ (n+1) * finrank ℂ (D.H n) := by
  refine (dim_bound _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), finrank ℂ (D.H n) :=
      Finset.sum_le_sum (fun i _ ↦ finrank_range_le (D.row n i))
    _ = _ := by simp

theorem dim_graph (ht : T^m = 0) : finrank ℂ (D.graph m) ≤ finrank ℂ V := by
  refine (dim_bound _ _).trans ?_
  exact (Finset.sum_le_sum (fun n _ ↦ D.dim_chain n)).trans_eq (dimension D.left ht)

include D in
theorem same_dim (hu : U^m = 0) (ht : T^m = 0) :
    finrank ℂ V = finrank ℂ W := by
  rw [← dimension D.left ht,← dimension D.right hu]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(D.e i).finrank_eq]

end Match
end BMSZ.Orbit.Jordan
