import CombUnipotent.Symmetric.MarkedMonomialLie
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Eigenvectors, coefficient derivatives and coordinate periods -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
open scoped Real
attribute [local instance 100] LieRing.ofAssociativeRing

theorem kernel_of_drop {U : Type} [AddCommGroup U] [Module ℂ U] (L : Submodule ℂ U)
    [FiniteDimensional ℂ L] (T : End ℂ U) (h : ∀ x ∈ L, T x ∈ L) (x : U) (hx : x ∉ L)
    (ht : T x ∈ L) :
    ∃ v : U, v ≠ 0 ∧ T v = 0 := by
  classical
  by_contra hno
  have hTinj : Function.Injective T := by
    intro y z hyz
    apply sub_eq_zero.mp
    by_contra hn
    exact hno ⟨y - z, hn, by rw [map_sub, hyz, sub_self]⟩
  have hRinj : Function.Injective (T.restrict h) := by
    intro a b hab
    apply Subtype.ext
    apply hTinj
    exact congrArg Subtype.val hab
  have hRsurj : Function.Surjective (T.restrict h) :=
    LinearMap.surjective_of_injective hRinj
  obtain ⟨y, hy⟩ := hRsurj ⟨T x, ht⟩
  apply hx
  have hyx : (y : U) = x := by
    apply hTinj
    exact congrArg Subtype.val hy
  rw [← hyx]
  exact y.property

theorem lower_span_stable {U : Type} [AddCommGroup U] [Module ℂ U] {m : ℕ}
    (b : Basis (Fin m) ℂ U) (i : Fin m) (D : End ℂ U) (w : Fin m → ℂ)
    (hw : ∀ k, D (b k) - w k • b k ∈ Submodule.span ℂ (b '' {j | j < k})) :
    ∀ x ∈ Submodule.span ℂ (b '' {j | j < i}), D x - w i • x ∈ Submodule.span ℂ (b '' {j | j < i}) := by
  let T : End ℂ U := D - w i • LinearMap.id
  let L : Submodule ℂ U := Submodule.span ℂ (b '' {j | j < i})
  have hTL : L ≤ L.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change k < i at hk
    have hb : b k ∈ L := Submodule.subset_span ⟨k, hk, rfl⟩
    have hD : D (b k) - w k • b k ∈ L :=
      (Submodule.span_mono (Set.image_mono
        (show {j | j < k} ⊆ {j | j < i} from fun _ h ↦ lt_trans h hk))) (hw k)
    have hDb : D (b k) ∈ L := by
      simpa only [sub_add_cancel] using L.add_mem hD (L.smul_mem (w k) hb)
    change T (b k) ∈ L
    simpa only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      L.sub_mem hDb (L.smul_mem (w i) hb)
  intro x hx
  have hxL : x ∈ L := hx
  have hmem := hTL hxL
  change T x ∈ L at hmem
  simpa only [L, T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using hmem

theorem outside_lower_span {U : Type} [AddCommGroup U] [Module ℂ U] {m : ℕ}
    (b : Basis (Fin m) ℂ U) (i : Fin m) :
    b i ∉ Submodule.span ℂ (b '' {j | j < i}) := by
  exact b.linearIndependent.notMem_span_image (lt_irrefl i)

theorem eigenvector_of_kernel {U : Type} [AddCommGroup U] [Module ℂ U] (D : End ℂ U) (c : ℂ)
    (h : ∃ v : U, v ≠ 0 ∧ (D - c • (LinearMap.id : End ℂ U)) v = 0) :
    ∃ v : U, v ≠ 0 ∧ D v = c • v := by
  obtain ⟨v, hv, hDv⟩ := h
  refine ⟨v, hv, ?_⟩
  change D v - c • v = 0 at hDv
  exact sub_eq_zero.mp hDv

theorem coefficient_translate {U : Type} [AddCommGroup U] [Module ℂ U] {G : Type} [Group G]
    (ρ : Representation ℂ G U) (p : ℂ → G) (hp : ∀ z t, p (z + t) = p z * p t) (D : End ℂ U)
    (hd : ∀ v (L : Dual ℂ U), HasDerivAt (fun t : ℂ ↦ L (ρ (p t) v)) (L (D v)) 0) (v : U)
    (L : Dual ℂ U) (z : ℂ) :
    HasDerivAt (fun t : ℂ ↦ L (ρ (p t) v)) (L (ρ (p z) (D v))) z := by
  have ha : HasDerivAt (fun t : ℂ ↦ L (ρ (p z) (ρ (p t) v)))
      (L (ρ (p z) (D v))) (z - z) := by
    rw [sub_self]
    exact hd v (L.comp (ρ (p z)))
  have hfun : (fun t : ℂ ↦ L (ρ (p z) (ρ (p (t - z)) v))) =
      (fun t : ℂ ↦ L (ρ (p t) v)) := by
    funext t
    rw [← Module.End.mul_apply, ← map_mul, ← hp, add_comm z, sub_add_cancel]
  have hs := ha.comp_sub_const z z
  rw [hfun] at hs
  exact hs

theorem integral_rate (f : ℂ → ℂ) (u : ℂ) (h0 : f 0 = 1) (hd : ∀ z, HasDerivAt f (f z * u) z)
    (hp : f (2 * π * Complex.I) = 1) :
    ∃ k : ℤ, u = (k : ℂ) := by
  apply integral_of_period u
  rw [← complex_exp_of_deriv f u h0 hd (2 * π * Complex.I)]
  exact hp

theorem dual_value_one {U : Type} [AddCommGroup U] [Module ℂ U] (v : U) (hv : v ≠ 0) :
    ∃ L : Dual ℂ U, L v = 1 := by
  exact Module.Projective.exists_dual_eq_one ℂ hv

theorem lattice_of_axes {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) (ν : Dual ℂ (diagonalLie B))
    (hv : ∀ i, ∃ k : ℤ, ν (basisAxis B i) = (k : ℂ)) :
    ν ∈ (lattice B a).Q := by
  choose k hk using hv
  refine ⟨fun i ↦ k (a.symm i), ?_⟩
  apply weight_ext B
  intro i
  rw [integralWeight_apply, numberedWeight_axis, a.symm_apply_apply, hk i]

theorem weight_index {m : ℕ} {Y : Type} (w : Fin m → Y) (y : Y) (h : y ∈ Finset.univ.val.map w) :
    ∃ i, w i = y := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h
  exact ⟨i, hi⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
