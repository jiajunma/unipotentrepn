import CombUnipotent.CountingProof.StandardModels
import CombUnipotent.CountingProof.AConditionsRank

/-! # The two unitary cases of Counting (6.19) and (6.23)

The form on the bad block stays the same even when the group label
changes. The rank is tested for evenness before taking its half. These
statements use the entire bad block and do not assume paired rows.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction Module

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {cv : Bool} {xs : DualPart}

theorem unitary_6_23 (X : UnitaryData V) (B : UnitaryData U) (G : UnitaryData W)
    (h : URelevant cv xs (X.form.indices ⊤))
    (hb : B.form.indices ⊤ = (badSize cv xs / 2, badSize cv xs / 2))
    (hg : G.form.indices ⊤ = residual (X.form.indices ⊤) (badSize cv xs / 2)) :
    finrank ℂ U = badSize cv xs ∧ HermitianSplit B.form ∧
      ∃ e, Isometry.Preserves (B.product G).form X.form e := by
  obtain ⟨_, hp, hq⟩ := (unitary_relevance_iff ..).mp h
  refine ⟨?_, (hermitianSplit_iff B.regular).mpr (by rw [hb]), ?_⟩
  · have he := h.1
    rw [← B.dimension, hb]
    dsimp
    omega
  · rw [Isometry.classify (B.product G).regular X.regular, B.product_indices, hb, hg]
    exact Prod.ext (Nat.add_sub_of_le hp) (Nat.add_sub_of_le hq)

theorem unitary_necessary (X : UnitaryData V) (B : UnitaryData U) (G : UnitaryData W)
    (hd : finrank ℂ U = badSize cv xs) (hb : HermitianSplit B.form)
    {e : (U × W) ≃ₗ[ℂ] V} (he : Isometry.Preserves (B.product G).form X.form e) :
    URelevant cv xs (X.form.indices ⊤) := by
  have h := (hermitianSplit_iff B.regular).mp hb
  have hv := B.dimension.trans hd
  have hw := (Isometry.classify (B.product G).regular X.regular).mp ⟨e, he⟩
  rw [B.product_indices] at hw
  rw [← hw]
  simp only [URelevant, Prod.fst_add, Prod.snd_add]
  omega

/-- In particular, the odd-rank cover cannot occur in (6.23). -/
theorem odd_cover_impossible (X : UnitaryData V) (B : UnitaryData U) (G : UnitaryData W)
    (ho : xs.sum % 2 = 1) (hd : finrank ℂ U = badSize true xs)
    (hb : HermitianSplit B.form) :
    ¬ ∃ e, Isometry.Preserves (B.product G).form X.form e := by
  rintro ⟨e, he⟩
  have h := unitary_necessary X B G hd hb he
  simpa [ho] using ((unitary_relevance_iff ..).mp h).1

theorem unitary_blocks (X : UnitaryData V) (hd : finrank ℂ V = xs.sum)
    (h : URelevant cv xs (X.form.indices ⊤)) :
    let k := badSize cv xs / 2
    let w := residual (X.form.indices ⊤) k
    let B := unitaryModel (k, k)
    let G := unitaryModel w
    B.form.indices ⊤ = (k, k) ∧ G.form.indices ⊤ = w ∧
      finrank ℂ (RowModel.model .D w).V = goodRankA xs (unitaryLabel cv) ∧
      finrank ℂ (RowModel.model .D (k, k)).V = badSize cv xs ∧ HermitianSplit B.form ∧
      ∃ e, Isometry.Preserves (B.product G).form X.form e := by
  refine ⟨unitary_indices _, unitary_indices _, ?_,
    unitary_6_23 X _ _ h (unitary_indices _) (unitary_indices _)⟩
  have hv := X.dimension.trans hd
  have he := ranks_add xs (unitaryLabel cv)
  rw [show badRankA xs (unitaryLabel cv) = badSize cv xs by
    rw [badRankA, unitary_parity]; rfl] at he
  obtain ⟨_, hp, hq⟩ := (unitary_relevance_iff ..).mp h
  have hb := h.1
  rw [unitary_dimension]
  dsimp only [TypeA.residual]
  omega

end BMSZ.Counting.Standard
