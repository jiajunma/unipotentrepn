import CombUnipotent.Analysis.IntegralCycleLifts

/-! # Injectivity on point fibres by clearing denominators -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap
open scoped Classical

universe u
variable {S H B : Type*} [CommRing S] [AddCommGroup B] [PartialOrder B]
  {L M N : Type u} [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]
  {I : Ideal S} {v : H → L →+ L} {w : H → M →+ M} {t : H → N →+ N}
  {U A : Submodule S L} {P : Submodule S M} {T : Submodule S N}

theorem Seq.clear (e : Seq (S := S) v w t) {a c : S}
    (ha : ∀ z, a • z ∈ P ⊔ e.q.ker) (hc : ∀ z ∈ P, e.q z = 0 → c • z = 0)
    {z : L} (hz : e.j z ∈ multiple M I) : (c*a) • z ∈ multiple L I := by
  have h (x : M) (hx : x ∈ multiple M I) : a • x ∈ P ⊔ I • e.q.ker := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr m _
      obtain ⟨b,hb,d,hd,he⟩ := Submodule.mem_sup.mp (ha m)
      rw [smul_comm,← he,smul_add]
      exact Submodule.mem_sup.mpr ⟨_,P.smul_mem r hb,_,Submodule.smul_mem_smul hr hd,rfl⟩
    intro x y hx hy
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  obtain ⟨b,hb,d,hd,he⟩ := Submodule.mem_sup.mp (h _ hz)
  have hd' : e.q d = 0 :=
    (Submodule.smul_le.mpr (fun _ _ _ hx ↦ e.q.ker.smul_mem _ hx) :
      I • e.q.ker ≤ e.q.ker) hd
  have hb' : e.q b = 0 := by
    have hq := congrArg e.q he
    rwa [map_add,hd',add_zero,map_smul,e.qj,smul_zero] at hq
  have hj : e.j ((c*a) • z) ∈ (multiple L I).map e.j := by
    rw [map_smul,mul_smul,← he,smul_add,hc _ hb hb',zero_add]
    apply Submodule.smul_mem
    rw [multiple,Submodule.map_smul'',Submodule.map_top,e.exact]
    exact hd
  obtain ⟨w,hw,he⟩ := hj
  exact e.inj he ▸ hw

end BMSZ.Analysis.SectionTen.Moment.Cycle
