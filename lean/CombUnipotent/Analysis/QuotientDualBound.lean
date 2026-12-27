import CombUnipotent.Analysis.QuotientDualRecognition

/-! # Definitions 6.5 and 6.9 for all vectors of the smooth dual -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open RadialPolynomial

variable {n : ℕ} {c η : ℝ} {Ξ : Coord n → ℝ} {H α E F V W : Type*} {t : H → Coord n}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {d : Geometry t α}

/-- Definition 6.5 with a positive function on the group and fixed continuous
seminorms on both full smooth spaces. Only the polynomial is required to be radial. -/
def Bounded (d : Geometry t α) (c η : ℝ) (Ξ : Coord n → ℝ)
    (π : H → V →L[ℂ] V) (C : Pairing V W) : Prop :=
  ∃ (Φ : H → ℝ) (p : Seminorm ℂ V) (q : Seminorm ℂ W),
    (∀ g, 0 < Φ g) ∧ BoundedOn d c η Ξ Φ ∧ Continuous p ∧ Continuous q ∧
    ∀ g x w, ‖C (π g x) w‖ ≤ p x * q w * Φ g

/-- Definition 6.9 with its strict threshold. -/
def Convergent (d : Geometry t α) (c ν N : ℝ) (Ξ : Coord n → ℝ)
    (π : H → V →L[ℂ] V) (C : Pairing V W) : Prop :=
  ∃ η, ν - N < η ∧ Bounded d c η Ξ π C

theorem Bounded.control {π : H → V →L[ℂ] V} {C : Pairing V W}
    (h : Bounded d c η Ξ π C) (hΞ : ∀ a, 0 < Ξ a) :
    ∃ (U : Coord n → ℝ) (p : Seminorm ℂ V) (q : Seminorm ℂ W),
      (∀ a, 0 < U a) ∧ IsBounded c η Ξ U ∧ Continuous p ∧ Continuous q ∧
      ∀ g x w, ‖C (π g x) w‖ ≤ p x * q w * U (t g) := by
  obtain ⟨Φ,p,q,_,hΦ,hp,hq,hb⟩ := h
  obtain ⟨U,⟨A,k,hA,hU⟩,h⟩ :=
    (definition_6_5 d (fun a ↦ (hΞ a).le) Φ).mp hΦ
  refine ⟨fun a ↦ A * invariantPoly k a * psi c a ^ η * Ξ a,p,q,fun a ↦
    mul_pos (mul_pos (mul_pos hA (invariantPoly_pos _ _))
      (Real.rpow_pos_of_pos (psi_pos _ _) _)) (hΞ a),
    ⟨A,k,hA,fun _ ↦ le_rfl⟩,hp,hq,fun g x w ↦ ?_⟩
  exact (hb g x w).trans (mul_le_mul_of_nonneg_left ((h g).trans (hU _))
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))

variable {D : Pairing E F} {L : H → E →L[ℂ] E}
  {π : H → (E ⧸ D.ker) →L[ℂ] (E ⧸ D.ker)} {C : Pairing (E ⧸ D.ker) W}

/-- The obstruction direction only requires a continuous comparison map. -/
theorem Bounded.reduced (h : Bounded d c η Ξ π C) (hΞ : ∀ a, 0 < Ξ a)
    (hl : ∀ g x, π g (D.ker.mkQ x) = D.ker.mkQ (L g x))
    (j : (F ⧸ D.flip.ker) →L[ℂ] W)
    (hj : ∀ x y, C x (j y) = Pairing.reduce D x y) :
    Nonempty (ReducedBound D L t c η Ξ) := by
  obtain ⟨U,p,q,hu,hU,hp,hq,hb⟩ := h.control hΞ
  refine ⟨⟨π,hl,p,q.comp j.toLinearMap,hp,hq.comp j.continuous,
    U,hu,hU,fun g x y ↦ ?_⟩⟩
  rw [← hj]
  exact hb g x (j y)

theorem of_reduced (h : Nonempty (ReducedBound D L t c η Ξ)) (hΞ : ∀ a, 0 ≤ Ξ a)
    (hl : ∀ g x, π g (D.ker.mkQ x) = D.ker.mkQ (L g x))
    (e : (F ⧸ D.flip.ker) ≃L[ℂ] W)
    (he : ∀ x y, C x (e y) = Pairing.reduce D x y) :
    Bounded d c η Ξ π C := by
  obtain ⟨Z⟩ := h
  refine ⟨Z.majorant ∘ t,Z.P,Z.Q.comp e.symm.toLinearEquiv.toLinearMap,fun g ↦ Z.pos _,
    (definition_6_5 d hΞ _).mpr ⟨Z.majorant,Z.growth,fun _ ↦ le_rfl⟩,
    Z.hp,Z.hq.comp e.symm.continuous,fun g x w ↦ ?_⟩
  have he' : C (π g x) w = Pairing.reduce D (Z.act g x) (e.symm w) := by
    obtain ⟨a,rfl⟩ := D.ker.mkQ_surjective x
    rw [← he,e.apply_symm_apply,hl,Z.act_mk]
  rw [he']
  exact Z.estimate g x (e.symm w)

theorem bounded_iff (d : Geometry t α) (hΞ : ∀ a, 0 < Ξ a)
    (hl : ∀ g x, π g (D.ker.mkQ x) = D.ker.mkQ (L g x))
    (e : (F ⧸ D.flip.ker) ≃L[ℂ] W)
    (he : ∀ x y, C x (e y) = Pairing.reduce D x y) :
    Bounded d c η Ξ π C ↔ Nonempty (ReducedBound D L t c η Ξ) :=
  ⟨fun h ↦ h.reduced hΞ hl e.toContinuousLinearMap he,
    fun h ↦ of_reduced h (fun a ↦ (hΞ a).le) hl e he⟩

/-- The strict convergence threshold can be read off at an attained endpoint. -/
theorem convergent_iff {π : H → V →L[ℂ] V} {C : Pairing V W}
    (h : IsGreatest {z : ℝ | Bounded d c z Ξ π C} η) (ν N : ℝ) :
    Convergent d c ν N Ξ π C ↔ ν - N < η := by
  constructor
  · rintro ⟨z,hz,hb⟩
    exact hz.trans_le (h.2 hb)
  · exact fun ht ↦ ⟨η,ht,h.1⟩

theorem greatest_iff (d : Geometry t α) (hΞ : ∀ a, 0 < Ξ a)
    (hl : ∀ g x, π g (D.ker.mkQ x) = D.ker.mkQ (L g x))
    (e : (F ⧸ D.flip.ker) ≃L[ℂ] W)
    (he : ∀ x y, C x (e y) = Pairing.reduce D x y) :
    IsGreatest {z : ℝ | Bounded d c z Ξ π C} η ↔
      IsGreatest {z : ℝ | Nonempty (ReducedBound D L t c z Ξ)} η := by
  simp_rw [bounded_iff d hΞ hl e he]

end BMSZ.Analysis.QuotientDual
