import CombUnipotent.Analysis.IntegralFockHalfCocycle

/-! # Reversal by a compact element on the positive projective family -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {l : ℕ} (A : Action G l)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem phase_inv (g : G) : A.phase g g⁻¹ = 1 := by
  have h : (A.lift g).undo.Positive := by
    obtain ⟨b,hb,e⟩ := A.pos g
    have he : (A.lift g).undo.value = star ((A.lift g).value) := by
      change pairing ((A.lift g).op.symm (Vacuum.vector l)) _ = _
      rw [← (A.lift g).iso,(A.lift g).op.apply_symm_apply,Implementer.value,
        pairing_wave,pairing_wave,← starRingEnd_apply,inner_conj_symm]
    refine ⟨b,hb,?_⟩
    rw [he,e,Complex.star_def,Complex.conj_ofReal]
  have hs (a : Point l) : (A.lift g⁻¹).sym a = (A.lift g).undo.sym a := by
    apply (A.lift g).sym.injective
    change _ = (A.lift g).sym ((A.lift g).sym.symm a)
    rw [← A.sym_mul,mul_inv_cancel,A.sym_one,MulEquiv.apply_symm_apply]
  apply A.phase_unique (g*g⁻¹)
  intro u
  rw [← A.phase_spec,(A.lift g⁻¹).unique_pos _ hs (A.pos _) h,mul_inv_cancel,
    Circle.coe_one,one_smul,A.one_op]
  exact (A.lift g).op.apply_symm_apply u

theorem phase_assoc (g b r : G) :
    A.phase g b * A.phase (g*b) r = A.phase b r * A.phase g (b*r) :=
  A.multiplier.assoc g b r

variable {j : G} (hk : (A.lift j).UnitaryFrame)

include hk in
theorem reflect_phase (a b c d : G) (ha : j*a = c*j) (hb : j*b = d*j) :
    A.phase a b = A.phase c d := by
  have h₁ := A.phase_assoc j a b
  have h₂ := A.phase_assoc c j b
  have h₃ := A.phase_assoc c d j
  rw [A.trivial_left hk,A.trivial_left hk,one_mul,mul_one,ha] at h₁
  rw [A.trivial_left hk,A.trivial_right hk,one_mul,one_mul,hb] at h₂
  rw [A.trivial_right hk,A.trivial_right hk,mul_one,one_mul] at h₃
  exact h₁.symm.trans (h₂.trans h₃.symm)

variable {γ : ℝ → G} (h₀ : γ 0 = 1) (hadd : ∀ t u, γ (t+u) = γ t * γ u)
  (hc : Continuous γ) (hr : ∀ t, j * γ t = γ (-t) * j)

include hk h₀ hadd hc hr in
theorem axis_phase : AxisPhase (fun t u ↦ A.phase (γ t) (γ u)) := by
  refine ⟨A.phase_cont.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)),
    fun t ↦ ?_,fun t ↦ ?_,fun t u r ↦ ?_,fun t ↦ ?_,fun t u ↦ ?_⟩
  · rw [h₀]; exact A.multiplier.left _
  · rw [h₀]; exact A.multiplier.right _
  · rw [hadd,hadd]; exact A.phase_assoc _ _ _
  · have h : γ (-t) = (γ t)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← hadd,neg_add_cancel,h₀])
    rw [h,A.phase_inv]
  exact (A.reflect_phase hk _ _ _ _ (hr t) (hr u)).symm

include hk h₀ hadd hc hr in
theorem axis_mul (t u : ℝ) (v : Model l) :
    (A.lift (γ (t+u))).op v = (A.lift (γ t)).op ((A.lift (γ u)).op v) := by
  have h : A.phase (γ t) (γ u) = 1 := (A.axis_phase hk h₀ hadd hc hr).trivial t u
  rw [A.phase_spec,h,Circle.coe_one,one_smul,hadd]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
include hk hr in
theorem axis_reverse (t : ℝ) (v : Model l) :
    (A.lift j).op ((A.lift (γ t)).op v) = (A.lift (γ (-t))).op ((A.lift j).op v) := by
  rw [A.phase_spec,A.phase_spec,A.trivial_left hk,A.trivial_right hk,hr]

end BMSZ.Analysis.Heisenberg.Canonical.Action
