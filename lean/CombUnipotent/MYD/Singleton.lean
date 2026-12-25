import CombUnipotent.MYD.Diagram

/-! # Singleton cycles for quasi-distinguished orbits -/

namespace ACResult

theorem ortho_step_length {γ : RootType} (ho : PBP.IsB γ ∨ γ = .D)
    (E : ILS) (p q : ℤ) (e f : Fin 2) : (AC.step [(1,E)] γ p q e f).length ≤ 1 := by
  rcases ho with (rfl|rfl)|rfl <;>
    simp [AC.step,thetaLift,ILS.thetaLift,ILS.thetaLift_MB,ILS.thetaLift_CD,twistBD]
      <;> split_ifs <;> simp

end ACResult

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {γ : RootType} {x y : ℕ} {τ σ υ ρ : PBP} {w : PPSet} {b : Bool}

theorem Quasi.cycle_length (hq : Quasi dp γ) (h : OrbitInput dp γ)
    (ht : (τ,w) ∈ extended dp γ) : (τ.cycle w).length ≤ 1 := by
  induction dp generalizing γ τ w with
  | nil =>
    rw [τ.cycle_empty w (empty_depth h ht)]
    cases τ.γ <;> decide
  | cons a dp ih =>
    obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
    by_cases hz : τ.depth = 0
    · rw [τ.cycle_empty w hz]; cases τ.γ <;> decide
    have hu := τ.isDescent_descended
    have hl : τ.γ.IsLiftFrom τ.descended.γ := hu.label.symm ▸ τ.isLiftFrom_nextType
    obtain ⟨hi,hv⟩ := descent_input h ht hu
    have hh := ih (hq.tail h hl) hi hv
    by_cases hm : τ.γ = .C ∨ τ.γ = .M
    · rw [cm_standard h ht hm hu hz (hq.strict h hm).ne']
      simp only [ACResult.cmAugment,ACResult.pre,List.length_map]; exact hh
    · have ho : PBP.IsB τ.γ ∨ τ.γ = .D := by cases he : τ.γ <;> simp_all [PBP.IsB]
      obtain ⟨hne,hfree⟩ := cycle_nonzero hi hv
      rw [hu.cycle_step hz]
      cases he : τ.descended.cycle (w.descend τ.γ) with
      | nil => contradiction
      | cons r t =>
        have hr := hfree.1 r (by rw [he]; exact List.mem_cons_self)
        have hn : t = [] := by rw [he,List.length_cons] at hh; exact List.length_eq_zero_iff.mp (by omega)
        subst t
        rw [show r = (1,r.2) from Prod.ext hr rfl]
        exact ACResult.ortho_step_length ho _ _ _ _ _

theorem Quasi.singleton (hq : Quasi dp γ) (h : OrbitInput dp γ)
    (ht : (τ,w) ∈ extended dp γ) :
    ∃ E, τ.cycle w = [(1,E)] ∧ IsDiagram dp γ E := by
  have hl := hq.cycle_length h ht
  obtain ⟨hn,hf⟩ := cycle_nonzero h ht
  cases he : τ.cycle w with
  | nil => contradiction
  | cons r t =>
    have hr : r ∈ τ.cycle w := by rw [he]; exact List.mem_cons_self
    have h₁ := hf.1 r hr
    have h₂ : t = [] := by rw [he,List.length_cons] at hl; exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨r.2,by rw [h₂]; exact congrArg (fun x ↦ [(x,r.2)]) h₁,cycle_diagram h ht hr⟩

/-- The actual orthogonal parameter set, combining both B labels. -/
structure BDParam (dp : DualPart) (b : Bool) (τ : PBP) (w : PPSet) : Prop where
  paint : τ ∈ bdList dp b ∅
  choice : w ∈ selections dp (bdLabel b)

theorem BDParam.type (t : BDParam dp b τ w) : ordinary τ.γ = ordinary (bdLabel b) :=
  (mem_bdSpecial.mp t.paint).1

theorem BDParam.orthogonal (t : BDParam dp b τ w) : PBP.IsB τ.γ ∨ τ.γ = .D :=
  bd_orthogonal t.type

theorem BDParam.special (t : BDParam dp b τ w) : Special dp τ :=
  (mem_bdSpecial.mp t.paint).2

theorem BDParam.mem (t : BDParam dp b τ w) : (τ,w) ∈ extended dp τ.γ := by
  apply (mem_extended _ _ _ _).mpr
  rw [← mem_selections,selections_of_ordinary t.type]
  exact ⟨t.choice,rfl,t.special.shapes_eq⟩

theorem BDParam.input (t : BDParam dp b τ w) (h : OrbitInput dp (bdLabel b))
    (hn : b = true ∨ dp ≠ []) : BDInput dp τ w := by
  refine BDInput.of_mem (h.of_ordinary t.type.symm) t.mem t.orthogonal ?_
  intro hd
  refine hn.resolve_left ?_
  intro hb
  have := t.type
  simp [hb,hd,bdLabel,ordinary] at this

theorem BDParam.singleton (t : BDParam dp b τ w) (h : OrbitInput dp (bdLabel b))
    (hq : Quasi dp (bdLabel b)) :
    ∃ E, τ.cycle w = [(1,E)] ∧ IsDiagram dp (bdLabel b) E := by
  obtain ⟨E,he,hd⟩ := (hq.of_ordinary t.type.symm).singleton (h.of_ordinary t.type.symm) t.mem
  exact ⟨E,he,hd.of_ordinary t.type⟩

theorem BDParam.double (t : BDParam (x :: y :: dp) b τ w)
    (h : OrbitInput (x :: y :: dp) (bdLabel b)) (u : τ.IsDescent υ) (v : υ.IsDescent ρ) :
    BDParam dp b ρ w.descendCM := by
  have ht := h.of_ordinary t.type.symm
  obtain ⟨hi,hu⟩ := descent_input ht t.mem u
  have hh := bd_double h t.paint u v
  have hw := ((mem_extended _ _ _ _).mp (descent_input hi hu v).2).1
  rw [PPSet.descend_orthogonal t.orthogonal,PPSet.descend_symplectic
    ((bd_tail h t.paint).middle u).1,← mem_selections,selections_of_ordinary (mem_bdSpecial.mp hh).1] at hw
  exact ⟨hh,hw⟩

theorem BDParam.det_singleton (t : BDParam dp b τ w) (h : OrbitInput dp (bdLabel b))
    (hq : Quasi dp (bdLabel b)) (e : Fin 2) :
    ∃ E, (τ.cycle w).pre e = [(1,E)] ∧ IsDiagram dp (bdLabel b) E := by
  obtain ⟨E,he,hd⟩ := t.singleton h hq
  rw [he]
  exact ⟨_,rfl,hd.det (bd_orthogonal (b := b) rfl) e⟩

end DualPart
