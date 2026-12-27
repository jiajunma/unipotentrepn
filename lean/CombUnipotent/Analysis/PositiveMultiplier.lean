import CombUnipotent.Analysis.PositiveCircle

/-! # A continuous central extension for a normalized projective oscillator -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open BMSZ.Analysis.Positive

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {l : ℕ} (A : Canonical.Action G l)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem phase_exists (g h : G) :
    ∃ z : Circle, ∀ u, (A.lift g).op ((A.lift h).op u) = (z : ℂ) • (A.lift (g*h)).op u := by
  obtain ⟨z,hz,hz'⟩ := ((A.lift h).trans (A.lift g)).projective (A.lift (g*h))
    (fun a ↦ (A.sym_mul g h a).symm)
  exact ⟨⟨z,by change z ∈ Metric.sphere (0 : ℂ) 1; simpa using hz⟩,hz'⟩

def phase (g h : G) := (A.phase_exists g h).choose

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem phase_spec (g h : G) (u : Model l) :
    (A.lift g).op ((A.lift h).op u) = (A.phase g h : ℂ) • (A.lift (g*h)).op u :=
  (A.phase_exists g h).choose_spec u

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem phase_unique (g : G) (z w : Circle)
    (h : ∀ u, (z : ℂ) • (A.lift g).op u = (w : ℂ) • (A.lift g).op u) : z = w := by
  apply Circle.ext
  have he := h ((A.lift g).op.symm (Vacuum.vector l))
  rw [(A.lift g).op.apply_symm_apply] at he
  exact smul_left_injective ℂ (vector_nonzero l) he

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem phase_vacuum (g h : G) : (A.phase g h : ℂ) =
    pairing ((A.lift g).op ((A.lift h).op (Vacuum.vector l)))
      ((A.lift (g*h)).op (Vacuum.vector l)) := by
  rw [phase_spec,pairing_wave,map_smul,inner_smul_right,← pairing_wave,
    (A.lift (g*h)).iso,unit,mul_one]

theorem wave_continuous (u : Model l) : Continuous fun p : G × G ↦
    wave ((A.lift p.1).op ((A.lift p.2).op u)) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h := half_pos hε
  have hc (x : Model l) := wave_cont.comp (A.strong x)
  filter_upwards [Metric.tendsto_nhds.mp (((hc ((A.lift p.2).op u)).comp
    continuous_fst).tendsto p) _ h, Metric.tendsto_nhds.mp
    (((hc u).comp continuous_snd).tendsto p) _ h] with q hq hr
  refine (dist_triangle _ (wave ((A.lift q.1).op ((A.lift p.2).op u))) _).trans_lt ?_
  have he (x y) : dist (wave ((A.lift q.1).op x)) (wave ((A.lift q.1).op y)) =
      dist (wave x) (wave y) := by
    rw [dist_eq_norm_sub,dist_eq_norm_sub,← map_sub,← map_sub,← map_sub]
    exact wave_isometry _ _ ((A.lift q.1).iso _ _)
  rw [he]
  exact (add_lt_add hr hq).trans_eq (add_halves ε)

theorem phase_cont : Continuous fun p : G × G ↦ A.phase p.1 p.2 := by
  apply continuous_induced_rng.mpr
  change Continuous fun p : G × G ↦ (A.phase p.1 p.2 : ℂ)
  simp only [A.phase_vacuum,pairing_wave]
  exact (wave_cont.comp ((A.strong _).comp continuous_mul)).inner (A.wave_continuous _)

def multiplier : Multiplier G Circle where
  value := A.phase
  left g := by
    apply A.phase_unique (1*g)
    intro u
    rw [← A.phase_spec,A.one_op,one_mul,Circle.coe_one,one_smul]
  right g := by
    apply A.phase_unique (g*1)
    intro u
    rw [← A.phase_spec,A.one_op,mul_one,Circle.coe_one,one_smul]
  assoc g h k := by
    apply A.phase_unique (g*h*k)
    intro u
    rw [Circle.coe_mul,Circle.coe_mul,mul_smul,mul_smul,← A.phase_spec,
      ← A.phase_spec,mul_assoc,← A.phase_spec,← map_smul,← A.phase_spec]
  cont := A.phase_cont

variable {H : Type*} [Group H] [TopologicalSpace H]

def linearize (p : H →* G) (hp : Continuous p) (z : H → Circle)
    (hz : Continuous z) (ho : z 1 = 1)
    (hm : ∀ g h, z (g*h) = z g * z h * A.phase (p g) (p h)) : Oscillator H l where
  atPoint g := (A.lift (p g)).rotate (z g) (z g).norm_coe
  one u := by
    change (z 1 : ℂ) • (A.lift (p 1)).op u = _
    rw [ho,map_one,Circle.coe_one,one_smul,A.one_op]
  mul g h u := by
    change (z (g*h) : ℂ) • (A.lift (p (g*h))).op u = (z g : ℂ) •
      (A.lift (p g)).op ((z h : ℂ) • (A.lift (p h)).op u)
    rw [hm,map_mul,Circle.coe_mul,Circle.coe_mul,map_smul,A.phase_spec,smul_smul,smul_smul]
  strong u := (show Continuous (fun g ↦ (z g : ℂ)) from continuous_subtypeVal.comp hz).smul
    ((A.strong u).comp hp)

variable {m : ℕ} (B : Canonical.Action G m)

abbrev double := A.multiplier.prod B.multiplier

def firstLift : Oscillator (A.double B).Total l :=
  A.linearize (A.double B).cover.proj (A.double B).cover.cont
    (fun g ↦ ((A.double B).phase g).1) (A.double B).phase_cont.fst rfl (fun _ _ ↦ rfl)

def lastLift : Oscillator (A.double B).Total m :=
  B.linearize (A.double B).cover.proj (A.double B).cover.cont
    (fun g ↦ ((A.double B).phase g).2) (A.double B).phase_cont.snd rfl (fun _ _ ↦ rfl)

theorem firstLift_sym (g : (A.double B).Total) (p : Point l) :
    ((A.firstLift B).atPoint g).sym p = (A.e ((A.double B).base g)).point p :=
  A.sym _ _

theorem lastLift_sym (g : (A.double B).Total) (p : Point m) :
    ((A.lastLift B).atPoint g).sym p = (B.e ((A.double B).base g)).point p :=
  B.sym _ _

end BMSZ.Analysis.Heisenberg.Canonical.Action
