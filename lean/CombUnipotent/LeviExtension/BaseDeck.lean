import CombUnipotent.LeviExtension.BaseMatrix

/-! # Separating the two sheets over a classical matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem square_matrix (hs : ClassicalCover s) :
    MatrixMap s (fun g ↦ s.vacuum g ^ 2) := by
  obtain ⟨p,hp⟩ := hs.square
  simp_rw [← hp]
  exact polynomial_matrix s p

/-- Split every regular function as a matrix polynomial plus the
vacuum times another matrix polynomial, allowing the inverse vacuum. -/
theorem split_sheets (hs : ClassicalCover s) {f : G → ℂ} (hf : f ∈ CoverRing.ring s) :
    ∃ p q : G → ℂ, MatrixMap s p ∧ MatrixMap s q ∧ ∀ g, f g = p g + s.vacuum g * q g := by
  have hv := square_matrix hs
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    rcases i with i|b
    · exact ⟨_,_,MatrixMap.coord ((finBasis ℂ (End ℂ V)).coord i),MatrixMap.constant 0,
        fun g ↦ by rw [mul_zero,add_zero]; rfl⟩
    cases b
    · refine ⟨_,_,MatrixMap.constant 0,hv.inv,?_⟩
      intro g
      change s.vacuum g⁻¹ = 0 + s.vacuum g * (s.vacuum g⁻¹)^2
      rw [zero_add,pow_two,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
    · exact ⟨_,_,MatrixMap.constant 0,MatrixMap.constant 1,
        fun g ↦ by rw [mul_one,zero_add]; rfl⟩
  | algebraMap c =>
    exact ⟨_,_,MatrixMap.constant c,MatrixMap.constant 0,fun g ↦ by rw [mul_zero,add_zero]; rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,q,hp,hq,ef⟩ := hf
    obtain ⟨u,v,hu,hv,eg⟩ := hg
    exact ⟨_,_,hp.add hu,hq.add hv,fun k ↦ by rw [Pi.add_apply,ef,eg]; ring⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p,q,hp,hq,ef⟩ := hf
    obtain ⟨u,v,hu,hw,eg⟩ := hg
    refine ⟨_,_,(hp.smul hu).add (hv.smul (hq.smul hw)),(hp.smul hw).add (hq.smul hu),?_⟩
    intro k
    simp only [Pi.mul_apply,ef,eg,smul_eq_mul]
    ring

omit [FiniteDimensional ℂ V] in
theorem equal_matrix {f : G → ℂ} (hf : MatrixMap s f) (x y : G)
    (h : s.rep x = s.rep y) : f x = f y := by
  obtain ⟨p,hp⟩ := matrix_polynomial hf
  rw [← hp,← hp,h]

theorem matrix_of_invariant (hs : ClassicalCover s)
    {f : G → ℂ} (hf : f ∈ CoverRing.ring s)
    (hinv : ∀ g c, s.rep c = 1 → f (g*c) = f g) : MatrixMap s f := by
  obtain ⟨p,q,hp,hq,e⟩ := split_sheets hs hf
  rcases hs.sheets with ⟨r,hr⟩ | ⟨c,hc,hv,_⟩
  · have hu : MatrixMap s s.vacuum := by
      rw [show (⇑s.vacuum) = fun g ↦ ev (s.rep g).toLinearMap r from
        funext fun g ↦ (hr g).symm]
      exact polynomial_matrix s r
    exact (funext e).symm ▸ hp.add (hu.smul hq)
  · suffices f = p by rwa [this]
    funext g
    have h : s.rep (g*c) = s.rep g := by rw [map_mul,hc,mul_one]
    have eq := hinv g c hc
    rw [e,e,equal_matrix hp _ _ h,equal_matrix hq _ _ h,map_mul,hv] at eq
    rw [e]
    linear_combination -eq / 2

end BMSZ.Theory.LeviExtension.CompactBase
