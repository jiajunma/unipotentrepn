import CombUnipotent.Homogeneous.RankDetection

/-! # Rank conservation on the complex interval of (4.9) -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen
open scoped Classical Fibres TensorProduct

variable {α β : Type} {P : Fibres α} {Q : Fibres β}
  {L : P.K →+ Q.K} {p x y : P.K}

theorem rank_eq_of_extension (h : (1 : ℂ) ⊗ₜ[ℤ] x = (1 : ℂ) ⊗ₜ[ℤ] y) :
    P.weak x = P.weak y := by
  have hr := congrArg (complexRank P) h
  rw [complexRank,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul] at hr
  exact injective_rank hr

/-- Complexification only needs to reflect the rank tests. -/
theorem complex_detection (h : TestsRanks P Q L p) {z : Classes P}
    (hz : z ∈ actual P) (hp : (classOrder P).le z ((1 : ℂ) ⊗ₜ[ℤ] p))
    (hl : L.toIntLinearMap.baseChange ℂ z = 0) : z = 0 := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv,he⟩ := classOrder_iff.mp hp
  have he' : (1 : ℂ) ⊗ₜ[ℤ] p = (1 : ℂ) ⊗ₜ[ℤ] (u+v) := by
    rw [TensorProduct.tmul_add,he,add_sub_cancel]
  have h₁ := rank_eq_of_extension (P := P) he'
  rw [map_add] at h₁
  have h₂ := congrArg (L.toIntLinearMap.baseChange ℂ) he'
  rw [TensorProduct.tmul_add,map_add,hl,zero_add,LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul] at h₂
  have h₃ := h.vanishes ((Fibres.nonneg P).mpr hu) ((Fibres.nonneg P).mpr hv) h₁
    (rank_eq_of_extension (P := Q) h₂)
  rw [h₃,TensorProduct.tmul_zero]

theorem complex_nonvanishing (h : TestsRanks P Q L p) {z : Classes P}
    (hz : (classOrder P).le 0 z) (hp : (classOrder P).le z ((1 : ℂ) ⊗ₜ[ℤ] p))
    (hn : z ≠ 0) : L.toIntLinearMap.baseChange ℂ z ≠ 0 := by
  rw [classOrder_iff,sub_zero] at hz
  exact mt (complex_detection h hz hp) hn

end BMSZ.Homogeneous
