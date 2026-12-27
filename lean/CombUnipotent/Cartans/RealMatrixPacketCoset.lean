import CombUnipotent.Cartans.RealMatrixPacketModule

/-! # Coset vectors inside the induced representation of a single line -/

noncomputable section

namespace BMSZ.Counting.Cartans.Line
open Module Representation
open scoped Classical ComplexConjugate Real

variable {W : Type} [Group W] (L : Line W)

abbrev Summand := IndV L.incl (characterLine L.sign)

def cosetVector (x : L.Points) : L.Summand :=
  IndV.mk L.incl (characterLine L.sign) x.out⁻¹ 1

theorem coset_vector_right (x : L.Points) (k : L.K) :
    IndV.mk L.incl (characterLine L.sign) (x.out * L.incl k)⁻¹ 1 =
      L.sign k • L.cosetVector x := by
  have h := Coinvariants.mk_inv_tmul ((leftRegular ℂ W).comp L.incl)
    (characterLine L.sign) (.single x.out⁻¹ 1) 1 k
  have hk : characterLine L.sign k 1 = L.sign k := mul_one _
  rw [hk] at h
  unfold cosetVector
  rw [← map_smul, smul_eq_mul, mul_one]
  simpa [IndV.mk] using h

theorem coset_vector_span :
    ⊤ ≤ Submodule.span ℂ (Set.range L.cosetVector) := by
  let U := Submodule.span ℂ (Set.range L.cosetVector)
  have hz : U.mkQ = 0 := by
    apply IndV.hom_ext L.incl (characterLine L.sign)
    intro w
    apply LinearMap.ext_ring
    change Submodule.Quotient.mk _ = (0 : L.Summand ⧸ U)
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    obtain ⟨⟨x,k⟩,hk⟩ := L.representatives.surjective w⁻¹
    change x.out * L.incl k = w⁻¹ at hk
    rw [← inv_eq_iff_eq_inv.mpr hk, L.coset_vector_right]
    exact U.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩)
  intro v _
  exact (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.congr_fun hz v)

theorem coset_vector_card [Finite W] [Fintype L.Points] :
    Fintype.card L.Points = finrank ℂ L.Summand := by
  apply Nat.cast_injective (R := ℂ)
  have h : ∀ x : L.Points, L.weight x 1 = 1 := by
    intro x
    rw [L.weight_fixed (k := 1) (by simp [Returns]), map_one]
  rw [← L.induced.char_one, L.fixed_formula]
  simp [h]

def cosetBasis [Finite W] : Basis L.Points ℂ L.Summand :=
  let _ := Fintype.ofFinite L.Points
  Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank
    L.coset_vector_span L.coset_vector_card) L.coset_vector_span

theorem coset_basis_apply [Finite W] (x : L.Points) : L.cosetBasis x = L.cosetVector x :=
  by rw [cosetBasis, Basis.mk_apply]

theorem coset_factor (w : W) (x : L.Points) :
    ∃! k : L.K, (L.move w x).out * L.incl k = w * x.out := by
  have h : L.move w x = QuotientGroup.mk (w * x.out) :=
    (congrArg (L.move w) (Quotient.out_eq x)).symm
  obtain ⟨k,hk⟩ := QuotientGroup.eq.mp ((Quotient.out_eq (L.move w x)).trans h)
  have he : (L.move w x).out * L.incl k = w * x.out := by rw [hk, mul_inv_cancel_left]
  exact ⟨k, he, fun l hl ↦ L.inj (mul_left_cancel (hl.trans he.symm))⟩

theorem induced_basis_action [Finite W] (w : W) (x : L.Points) :
    ∃ c : ℂ, L.induced w (L.cosetBasis x) = c • L.cosetBasis (L.move w x) ∧
      ∀ a : L.K, L.Returns x w a → c = L.sign a := by
  obtain ⟨k,hk,huniq⟩ := L.coset_factor w x
  refine ⟨L.sign k, ?_, ?_⟩
  · rw [L.coset_basis_apply, L.coset_basis_apply, ← L.coset_vector_right, hk]
    exact (ind_mk _ _ _ _ _).trans (by rw [mul_inv_rev])
  · intro a ha
    have h := (L.fixed x w).mpr ⟨a,ha⟩
    exact congrArg L.sign (huniq a (by rw [h]; exact ha)).symm

end BMSZ.Counting.Cartans.Line
