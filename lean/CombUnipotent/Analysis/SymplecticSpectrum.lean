import CombUnipotent.Analysis.SymplecticHowe

/-! # The symplectic spectrum of the actual Hom action -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  [FiniteDimensional ℂ V] {hd : C.IsHoweDual D}
  {I I' : Type*} [Fintype I] [Fintype I']
  {n m c z z' : ℕ} {t : Coord n} {r : Coord m}
  {a : I → ℝ} {b : I' → ℝ}

omit [FiniteDimensional ℂ V] in
section
namespace Adapted

variable (F : Adapted C l) (g : C.realGroup) (U : Phase l ≃ₗᵢ[ℝ] Phase l) {w : Coord l}

def coordinates : V ≃ₗ[ℂ] CPhase l := F.e.symm.trans (extendEquiv U)

@[simp] theorem value (x : Phase l) : F.coordinates U (F.vec x) = inc (U x) := by
  simp [coordinates,vec]

theorem diagonal
    (hu : ∀ x i, U (F.act g x) i = exp (pm (w i.1) i.2) * U x i)
    (v : V) : F.coordinates U (g.val v) = phaseValues w * F.coordinates U v := by
  have hp (x : Phase l) :
      F.coordinates U (g.val (F.vec x)) = phaseValues w * F.coordinates U (F.vec x) := by
    rw [← F.act_vec,F.value,F.value]
    funext i
    simp [phaseValues,hu]
  obtain ⟨x,rfl⟩ := F.e.surjective v
  have he : F.e x = F.vec (realPart x) + Complex.I • F.vec (imaginary x) := by
    simp only [vec,← map_smul,← map_add,split]
  rw [he,map_add,map_smul,map_add,map_smul,map_add,map_smul,hp,hp,mul_add,mul_smul_comm]

end Adapted
end

theorem spectrum (F : Adapted (C.howeSpace D hd) l)
    (g : C.realGroup) (h : D.realGroup)
    (B : Basis I ℂ V) (B' : Basis I' ℂ W) (sa : Spectrum c z t a) (sb : Spectrum c z' r b)
    (hg : ∀ i, g.val (B i) = (a i : ℂ) • B i) (hh : ∀ i, h.val (B' i) = (b i : ℂ) • B' i)
    (hL : ∀ x, g.val (C.L (g.val x)) = C.L x)
    (hL' : ∀ y, h.val (D.L (h.val y)) = D.L y) :
    ∃ (w : Coord l) (U : Phase l ≃ₗᵢ[ℝ] Phase l),
      Nonempty (Weights.Symplectic (fun i ↦ (a i)⁻¹) b w) ∧
      (∀ x, U (turn l x) = turn l (U x)) ∧
      (∀ x i, U (F.act (pair hd g h) x) i = exp (pm (w i.1) i.2) * U x i) := by
  have hp := pair_polar F g h B B' sa sb hg hh hL hL'
  have he : 2 * l = finrank ℝ (Phase l) := by simp [Phase,finrank_euclideanSpace,mul_comm]
  obtain ⟨w,U,hw,hJ,hu⟩ := hp.diagonal he
  refine ⟨w,U,?_,hJ,hu⟩
  apply symplectic_of_hom B B' g.val h.val sa hg hh (F.coordinates U) hw
  intro X
  rw [← pair_apply (hd := hd)]
  exact F.diagonal (pair hd g h) U hu X

end BMSZ.Analysis.Symplectic
