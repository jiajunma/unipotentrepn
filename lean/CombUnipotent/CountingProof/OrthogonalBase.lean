import CombUnipotent.CountingProof.OrthogonalLists

/-! # The initial lists of the signature recurrence -/

namespace PBP

theorem empty_eq {τ σ : PBP} (h : τ.depth = 0) (k : σ.depth = 0) (hl : τ.γ = σ.γ) :
    τ = σ := by
  obtain ⟨hp,hq⟩ := τ.depth_zero.mp h
  obtain ⟨hp',hq'⟩ := σ.depth_zero.mp k
  exact ext'' hl
    (PaintedYoungDiagram.eq_on (hp.trans hp'.symm)
      fun _ _ hm ↦ (YoungDiagram.notMem_bot _ (hp ▸ hm)).elim)
    (PaintedYoungDiagram.eq_on (hq.trans hq'.symm)
      fun _ _ hm ↦ (YoungDiagram.notMem_bot _ (hq ▸ hm)).elim)

theorem empty_D_info {τ : PBP} (h : τ.depth = 0) (hg : τ.γ = .D) :
    τ.signature = (0,0) ∧ τ.paperTailSymbols = [] := by
  have a := empty_signature h
  have b := τ.paperTailSymbols_length_D hg
  obtain ⟨hp,hq⟩ := empty_cols h
  rw [tailLen_D,hp,hq] at b
  simp [tag,hg,Prod.ext_iff] at a
  exact ⟨Prod.ext a.1 a.2,List.length_eq_zero_iff.mp b⟩

end PBP

namespace DualPart
open BMSZ.Orbit SignatureCounts
variable {dp : DualPart} {b : Bool} {τ σ : PBP} {c : TailClass}

theorem bd_base (h : OrbitInput dp (bdLabel b))
    (hm : ∀ τ ∈ bdList dp b ∅, τ.signature ∈ (recurse b dp).get (tailClass τ))
    (hi : ∀ τ ∈ bdList dp b ∅, ∀ σ ∈ bdList dp b ∅, tailClass τ = tailClass σ →
      τ.signature = σ.signature → τ = σ) :
    Recovers (bdList dp b ∅) (recurse b dp) := by
  apply perm_parts (htot := bd_total h) (ht := fun _ ↦ rfl)
  intro c
  have hin : ((part (bdList dp b ∅) c).map PBP.signature).Nodup := by
    refine (nodup_part (nodup_bdList _ _ _)).map_on ?_
    intro τ ht σ hs
    obtain ⟨ha,hc⟩ := mem_part.mp ht
    obtain ⟨hb,hd⟩ := mem_part.mp hs
    exact hi τ ha σ hb (hc.trans hd.symm)
  apply hin.subperm
  intro u hu
  obtain ⟨τ,ht,rfl⟩ := List.mem_map.mp hu
  obtain ⟨htm,rfl⟩ := mem_part.mp ht
  exact hm τ htm

theorem bd_empty_D (h : OrbitInput [] (bdLabel false)) :
    Recovers (bdList [] false ∅) (recurse false []) := by
  have ha {τ : PBP} (ht : τ ∈ bdList [] false ∅) : τ.γ = .D ∧ τ.depth = 0 := by
    obtain ⟨he,hs⟩ := mem_bdSpecial.mp ht
    have hg := ((bd_cases he).resolve_left (by simp)).2
    exact ⟨hg,empty_depth (h.of_ordinary he.symm) hs.extended_empty⟩
  apply bd_base h
  · intro τ ht
    obtain ⟨hg,hd⟩ := ha ht
    obtain ⟨hs,hx⟩ := PBP.empty_D_info hd hg
    simp [hs,tailClass,PBP.paperTailSymbol,hx,recurse,Triple.get]
  · intro τ ht σ hs _ _
    exact PBP.empty_eq (ha ht).2 (ha hs).2 ((ha ht).1.trans (ha hs).1.symm)

theorem b_one_data (h : OrbitInput dp (bdLabel true)) (hl : dp.length ≤ 1)
    (ht : τ ∈ bdList dp true ∅) :
    PBP.IsB τ.γ ∧ τ.HasTail ∧ τ.descended.depth = 0 ∧ τ.descended.γ = .M ∧
      τ.signature.1 + τ.signature.2 = 2*(first dp / 2)+1 := by
  obtain ⟨he,hs⟩ := mem_bdSpecial.mp ht
  have hb := ((bd_cases he).resolve_right (by simp)).2
  have hv := h.of_ordinary he.symm
  have ht' := hs.extended_empty
  have hu := τ.isDescent_descended
  have hi := extended_dimension hv ht'
  refine ⟨hb,hasTail_of_extended ht' (.inl hb),?_,?_,?_⟩
  · cases dp with
    | nil => exact hu.empty (empty_depth hv ht')
    | cons x dp =>
      obtain rfl : dp = [] := by simpa using hl
      obtain ⟨a,b⟩ := descent_input hv ht' hu
      exact empty_depth a b
  · rcases hb with hg|hg <;> simp [hu.label,PBP.nextType,hg,PBP.descentType]
  · have hi' : τ.signature.1 + τ.signature.2 = dp.sum + 1 := by
      rcases hb with hg|hg <;> simpa only [hg,orbitDim] using hi
    rw [hi']
    cases dp with
    | nil => rfl
    | cons x dp =>
      obtain rfl : dp = [] := by simpa using hl
      have hx : x % 2 = 0 := h.head_mod
      simp; omega

theorem bd_one_B (h : OrbitInput dp (bdLabel true)) (hl : dp.length ≤ 1) :
    Recovers (bdList dp true ∅) (recurse true dp) := by
  apply bd_base h
  · intro τ ht
    obtain ⟨_,hh,he,_,hd⟩ := b_one_data h hl ht
    have hs : recurse true dp = singleB (first dp / 2) := by
      cases dp with
      | nil => rfl
      | cons x dp =>
        obtain rfl : dp = [] := by simpa using hl
        rfl
    rw [hs,mem_singleB]
    refine ⟨hd,?_⟩
    obtain ⟨hp,hq⟩ := PBP.single_weights τ.isDescent_descended he hh
    have hr := hh.range
    rw [← τ.tailExp_cast] at hp
    have hc := hh.tailClass_d
    cases hg : tailClass τ <;> simp only [hg,Range] at hr ⊢
    · have := hq (hc.mp hg); omega
    all_goals omega
  · intro τ ht σ hs hc he
    obtain ⟨hb,hh,hu,ha,_⟩ := b_one_data h hl ht
    obtain ⟨_,hk,hv,ha',_⟩ := b_one_data h hl hs
    have hd := PBP.empty_eq hu hv (ha.trans ha'.symm)
    obtain ⟨h₁,h₂⟩ := mem_bdSpecial.mp ht
    obtain ⟨h₃,h₄⟩ := mem_bdSpecial.mp hs
    exact prop_3_15_b h₂ h₄ (.inl hb) (h₁.trans h₃.symm) τ.isDescent_descended
      (hd.symm ▸ σ.isDescent_descended) he (hh.same_epsilon hk hc)

end DualPart
