import CombUnipotent.Analysis.StarGenerationPointwise

/-! # A seminorm comparison tested only on the two compact finite modules -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay
open MeasureTheory Filter Topology QuotientDual OpenCell.Kernels SectionTen.Moment

variable {G K X : Type*} [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {t : G →* X →L[ℂ] X} {i : K →* G}

def finiteSpace (i : K →* G) (t : G →* X →L[ℂ] X) : Submodule ℂ X where
  carrier := {x | FiniteOrbit i t x}
  zero_mem' := by
    apply Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℂ X))
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    dsimp only
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    let S (u) := Submodule.span ℂ (Set.range fun k ↦ t (i k) u)
    have : FiniteDimensional ℂ (S x) := hx
    have : FiniteDimensional ℂ (S y) := hy
    apply Submodule.finiteDimensional_of_le (S₂ := S x ⊔ S y)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    dsimp only
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span (Set.mem_range_self k),_,
      Submodule.subset_span (Set.mem_range_self k),rfl⟩
  smul_mem' := by
    intro c x hx
    let S := Submodule.span ℂ (Set.range fun k ↦ t (i k) x)
    have : FiniteDimensional ℂ S := hx
    apply Submodule.finiteDimensional_of_le (S₂ := S)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    dsimp only
    rw [map_smul]
    exact S.smul_mem c (Submodule.subset_span (Set.mem_range_self k))

variable [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
  [PolynormableSpace ℂ X] [T2Space X]

theorem finite_dense (hc : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ}) :
    Dense (finiteSpace i t : Set X) := by
  let S := (finiteSpace i t).topologicalClosure
  have := separating (X := X)
  have := separating_quotient (finiteSpace i t).isClosed_topologicalClosure
  intro x
  change x ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  let P := L.comp S.mkQL
  have hm (κ : K → ℂ) (hk : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * P (t (i k)⁻¹ x) ∂dk) = 0 := by
    obtain ⟨v,hv,he⟩ := orbit_of_average hc ha hk hf x
    have hq : S.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      ((finiteSpace i t).le_topologicalClosure hv)
    exact (he P).symm.trans ((congrArg L hq).trans (map_zero L))
  have ht := detect (separates_compact K) (P.continuous.comp (hc x)) hm 1
  simp only [Function.comp_apply,map_one,inv_one] at ht
  exact ht

variable [MeasurableSpace G] [TopologicalSpace G] {dg : Measure G}
  {w : G → ℝ} (W : Weight dg w) {v : X}

def Weight.Algebraic (i : K →* G) (t : G →* X →L[ℂ] X) (v : X) : Prop :=
  ∀ n, ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ L : X →L[ℂ] ℂ, CompactFunctional i t L →
    Integrable (fun g ↦ W.size n g * ‖L (t g v)‖) dg →
      ∀ x, FiniteOrbit i t x → ‖L x‖ ≤ p x * ∫ g, W.size n g * ‖L (t g v)‖ ∂dg

theorem Weight.of_algebraic (hc : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (h : W.Algebraic i t v) : W.FiniteLower i t v := by
  intro n
  obtain ⟨p,hp,hq⟩ := h n
  refine ⟨p,hp,fun L hL hi x ↦ ?_⟩
  exact closure_minimal (fun y hy ↦ hq L hL hi y hy)
    (isClosed_le L.continuous.norm (hp.mul continuous_const)) (finite_dense hc ha x)

end BMSZ.Analysis.StarExact.Decay
