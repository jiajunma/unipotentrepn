import CombUnipotent.Analysis.PositivePeterDense

/-! # The right regular representation of a compact Hausdorff group is faithful -/

noncomputable section
namespace BMSZ.Analysis.Positive.PeterWeyl
open MeasureTheory MeasureTheory.Measure
variable {K : Type*} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [T2Space K] [CompactSpace K]

section Picture
variable [MeasurableSpace K] [BorelSpace K] [CompactSpace (⊤ : Subgroup K)]
  (dk : Measure (⊤ : Subgroup K)) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

def regular : Iwasawa dk where
  κ k := ⟨k,Subgroup.mem_top _⟩
  j _ := 1
  cont_κ := continuous_id.subtype_mk _
  cont_j := continuous_const
  pos _ := one_pos
  κK _ := rfl
  jK _ := rfl
  κ_mul _ _ := rfl
  j_mul _ _ := (one_mul _).symm
  jac g f _ := by
    have : dk.IsMulRightInvariant :=
      ⟨fun y ↦ isHaarMeasure_eq_of_isProbabilityMeasure (dk.map (· * y)) dk⟩
    simp only [one_pow,one_mul]
    exact integral_mul_right_eq_self f (⟨g,Subgroup.mem_top _⟩ : (⊤ : Subgroup K))

omit [CompactSpace K] in
theorem faithful : Function.Injective (regular dk).representation := by
  intro x y he
  by_contra h
  let u : (⊤ : Subgroup K) := ⟨x,Subgroup.mem_top _⟩
  let v : (⊤ : Subgroup K) := ⟨y,Subgroup.mem_top _⟩
  have huv : u ≠ v := fun hh ↦ h (congrArg Subtype.val hh)
  obtain ⟨f,hf,hf',_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := u)) (isClosed_singleton (x := v))
    (Set.disjoint_singleton.mpr huv)
  let F : C((⊤ : Subgroup K),ℂ) := ⟨fun a ↦ f a,f.continuous.ofReal⟩
  have h₁ := congrArg (fun A ↦ A (Iwasawa.embed dk F)) he
  change (regular dk).representation u (Iwasawa.embed dk F) =
    (regular dk).representation v (Iwasawa.embed dk F) at h₁
  rw [Iwasawa.representation_embed,Iwasawa.representation_embed] at h₁
  have h₂ := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) dk h₁
  have h₃ := DFunLike.congr_fun h₂ 1
  rw [Iwasawa.act_K,Iwasawa.act_K,one_mul,one_mul] at h₃
  change (↑(f u) : ℂ) = (↑(f v) : ℂ) at h₃
  have hu : f u = 0 := hf (Set.mem_singleton _)
  have hv : f v = 1 := hf' (Set.mem_singleton _)
  simp [hu,hv] at h₃

end Picture

universe u
theorem exists_faithful (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K] :
    ∃ (P : Type u) (_ : NormedAddCommGroup P) (_ : InnerProductSpace ℂ P)
      (_ : CompleteSpace P) (π : Action K P),
      Function.Injective π ∧ ∀ v, Continuous fun k ↦ π k v := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : CompactSpace (⊤ : Subgroup K) := isCompact_iff_compactSpace.mp
    (show IsCompact (↑(⊤ : Subgroup K) : Set K) from isCompact_univ)
  let dk : Measure (⊤ : Subgroup K) := haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨haarMeasure_self⟩
  exact ⟨↥(Iwasawa.Space dk),inferInstance,inferInstance,inferInstance,(regular dk).representation,faithful dk,(regular dk).strong⟩

end BMSZ.Analysis.Positive.PeterWeyl
