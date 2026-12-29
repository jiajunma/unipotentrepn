import CombUnipotent.Analytic.Lower
import CombUnipotent.Analytic.Pieces

/-! # Splitting highest vectors in the adjoint representation -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module
variable {L : Type*} [LieRing L] {h e f : L}

/-- A lowest vector in the raising image vanishes. The proof uses finite strings. -/
theorem image_kernel_disjoint [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (t : IsSl2Triple h e f)  :
    Disjoint (LinearMap.range (toEnd ℂ L L e)) (LinearMap.ker (toEnd ℂ L L f)) := by
  let F := toEnd ℂ L L f
  have aux : ∀ n : ℕ, ∀ z : L, ⁅f, ⁅e, z⁆⁆ = 0 → (F ^ n) z = 0 → ⁅e, z⁆ = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hk hz
      have hz' : z = 0 := by simpa using hz
      rw [hz', lie_zero]
    | succ n ih =>
      intro z hk hz
      have he := ih (⁅h, z⁆ - (n : ℂ) • z) (shift_lowering t hk (n : ℂ))
        (cut_lowering t n hk hz)
      rw [shift_of_raising t z (n : ℂ)] at he
      by_contra hne
      exact nonnegative_primitive t hne hk n (sub_eq_zero.mp he)
  obtain ⟨n, hn⟩ : IsNilpotent F := (adjointAction t).flip.nil
  apply Submodule.disjoint_def.mpr
  rintro v ⟨z, rfl⟩ hk
  exact aux n z (LinearMap.mem_ker.mp hk) (by rw [hn]; rfl)

/-- Decompose a highest vector in any stable subspace by the length of its lowering string. -/
theorem highest_decomposition [LieAlgebra ℂ L] (t : IsSl2Triple h e f) (K : Submodule ℂ L)
    (hs : ∀ x ∈ K, ⁅h, x⁆ ∈ K) (n : ℕ) {x : L} (hx : x ∈ K) (he : ⁅e, x⁆ = 0)
    (hf : (toEnd ℂ L L f ^ n) x = 0) :
    x ∈ pieces h e K n := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hf
    rw [hx0]
    exact Submodule.zero_mem _
  | succ n ih =>
    let y := ⁅h, x⁆ - (n : ℂ) • x
    have hyK : y ∈ K := K.sub_mem (hs x hx) (K.smul_mem _ hx)
    have hey : ⁅e, y⁆ = 0 := by
      dsimp [y]
      rw [shift_of_raising t, he, lie_zero, smul_zero, sub_zero]
    have hfy : (toEnd ℂ L L f ^ n) y = 0 :=
      cut_lowering t n (by rw [he, lie_zero]) hf
    have hy : y ∈ pieces h e K n := ih hyK hey hfy
    obtain ⟨z, hz, hzeq⟩ := solve_shift hy
    obtain ⟨hzK, hez⟩ := pieces_support hz
    have hw : ⁅h, x - z⁆ = (n : ℂ) • (x - z) := by
      rw [lie_sub, smul_sub, sub_eq_iff_eq_add.mp hzeq]
      dsimp [y]
      abel
    have hxz : x - z ∈ pieces h e K (n + 1) := by
      apply Submodule.subset_span
      exact ⟨K.sub_mem hx hzK, by rw [lie_sub, he, hez, sub_zero],
        n, Nat.lt_succ_self n, hw⟩
    have hz' : z ∈ pieces h e K (n + 1) :=
      pieces_mono h e K (Nat.le_succ n) hz
    simpa only [sub_add_cancel] using
      (pieces h e K (n + 1)).add_mem hxz hz'

/-- A stable subspace containing every highest vector exhausts the representation. -/
theorem span_from_highest (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E F : Module.End ℂ V) (S : Submodule ℂ V) (he : ∀ x ∈ S, E x ∈ S) (hf : ∀ x ∈ S, F x ∈ S)
    (d : Disjoint (LinearMap.range E) (LinearMap.ker F)) (d' : Disjoint (LinearMap.range F)
    (LinearMap.ker E)) (hn : IsNilpotent E) (hk : LinearMap.ker E ≤ S) :
    S = ⊤ := by
  have d₁ := restrict_disjoint V E F S he hf d
  have d₂ := restrict_disjoint V F E S hf he d'
  have hs := lift_cross_split V E F S he hf
    (cross_split S (E.restrict he) (F.restrict hf) d₁ d₂)
  exact nilpotent_descent V E S hn (split_lift V E F S d hk hs)

theorem span_stable [LieAlgebra ℂ L] (t : IsSl2Triple h e f) :
    (∀ x ∈ Submodule.span ℂ (weights h), (toEnd ℂ L L e) x ∈ Submodule.span ℂ (weights h)) ∧ (∀ x ∈ Submodule.span ℂ (weights h), (toEnd ℂ L L f) x ∈ Submodule.span ℂ (weights h)) := by
  constructor
  · intro x hx
    exact weight_action (t.lie_h_e_smul ℂ) hx
  · intro x hx
    have hF : ⁅h, f⁆ = (-2 : ℂ) • f := by
      rw [t.lie_lie_smul_f ℂ, neg_smul]
    exact weight_action hF hx

end BMSZ.Counting.Analytic
