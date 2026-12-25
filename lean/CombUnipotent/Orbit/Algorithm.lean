import CombUnipotent.Orbit.Nonvanishing
import CombUnipotent.Orbit.Dimension

/-!
# From the extended painting algorithm to the nilpotent orbit

Every term in a successful computation belongs to the dual complex orbit.
Both choices of the odd orthogonal extension are included. This proof
uses the actual computed descent chain and allows trailing zero pairs.
-/

namespace BMSZ.Orbit
open DualPart SYD

variable {dp : DualPart} {γ δ : RootType} {τ υ : PBP} {wp : PPSet} {ac : ACResult}
  {X : ILS} {x : ℕ}

theorem partition_bv (h : OrbitInput dp γ) :
    Partition (orthogonal (ordinary γ)) (bvCols dp γ) := by
  have hp := bvCols_spec h
  exact ⟨hp.sorted, by cases γ <;> exact hp.nilParity⟩

theorem good_bv (h : OrbitInput dp γ) (hd : γ = .D → dp ≠ []) :
    Good (ordinary γ) (bvCols dp γ) (orbitDim (orbitDescent dp γ) γ.dualDescent) := by
  have hg := bv_good h hd
  refine ⟨hg.1,?_⟩
  have ha := hg.2
  cases γ <;> first
    | exact ha
    | simp [ordinary, orthogonal, quaternionic] at ha ⊢; omega

theorem descent_labels (hl : γ.IsLiftFrom δ) :
    ordinary δ = (ordinary γ).dual ∧
    bvCols dp δ = bvCols dp γ.dualDescent ∧
    (OrbitInput dp γ.dualDescent → OrbitInput dp δ) := by
  rcases hl with h|h
  · subst δ; exact ⟨ordinary_dual _, rfl, id⟩
  · subst γ
    cases δ <;> refine ⟨rfl,rfl,fun h ↦ ?_⟩ <;> try exact h
    exact ⟨h.sorted,h.positive,h.parity,by simp,by simp⟩

/-- The actual label of the smaller painting may be B⁻. -/
theorem situation_bv (h : OrbitInput (x :: dp) γ) (hl : γ.IsLiftFrom δ)
    (hv : X.ValidFor δ) (he : HasShape X.unmark (bvCols dp δ)) :
    Situation (ordinary γ) (bvCols (x :: dp) γ) X.unmark := by
  obtain ⟨ho,hc,hi⟩ := descent_labels (dp := dp) hl
  have hs := he.size (bvCols_spec (hi h.tail)).sorted
  rw [hc, (bvCols_spec h.tail).dimension] at hs
  have hn : orbitDescent (x :: dp) γ = dp := by cases γ <;> rfl
  refine ⟨partition_bv h, ho ▸ unmark_typed hv, ?_, fun i ↦ ?_⟩
  · rw [hs, ← hn]; exact good_bv h (by simp)
  · have hh := (bv_moment_descent h).2
    rw [hn] at hh
    rw [hs,hh,← hc,he i]

theorem empty_card (μ : YoungDiagram) : μ.card = 0 ↔ μ = ⊥ := by
  rw [YoungDiagram.card, Finset.card_eq_zero]
  constructor
  · intro he
    ext p
    simp [he]
  · rintro rfl; rfl

theorem depth_iff (h : OrbitInput dp γ) (ht : (τ,wp) ∈ extended dp γ) :
    τ.depth = 0 ↔ orbitDim dp γ = oddDimension γ := by
  obtain ⟨_,_,hp,hq⟩ := (mem_extended _ _ _ _).mp ht
  have ha := shapes_dimension h (wp := ∅) (Finset.mem_powerset.mpr (Finset.empty_subset _))
  rw [τ.depth_zero,hp,hq,← empty_card,← empty_card]
  omega

theorem empty_depth (h : OrbitInput [] γ) (ht : (τ,wp) ∈ extended [] γ) :
    τ.depth = 0 := (depth_iff h ht).mpr (by cases γ <;> rfl)

theorem base_shape (h : OrbitInput dp γ) (he : orbitDim dp γ = oddDimension γ)
    {z : ℤ × ILS} (hz : z ∈ AC.base γ) :
    HasShape (ILS.unmark z.2) (bvCols dp γ) := by
  have hp := (bvCols_spec h).positive
  have hs := (bvCols_spec h).dimension.trans he
  have ho : oddDimension γ ≤ 1 := by cases γ <;> decide
  cases hc : bvCols dp γ with
  | nil =>
    rw [hc] at hs
    cases γ <;> simp [AC.base, oddDimension] at hs hz <;> subst z <;> intro i <;> rfl
  | cons x xs =>
    rw [hc] at hp hs
    have hx := hp x List.mem_cons_self
    cases xs with
    | nil =>
      simp only [List.sum_cons,List.sum_nil] at hs
      have : x = 1 := by omega
      subst x
      cases γ <;> simp [AC.base, oddDimension] at hs hz <;> subst z <;> intro i <;> rfl
    | cons y ys =>
      have hy := hp y (by simp)
      simp only [List.sum_cons] at hs
      omega

theorem base_compute_shape (h : OrbitInput dp γ) (ht : (τ,wp) ∈ extended dp γ)
    (hb : τ.depth = 0) (ha : τ.computeAC wp = some ac) :
    ∀ z ∈ ac, HasShape (ILS.unmark z.2) (bvCols dp γ) := by
  have he := (mem_extended _ _ _ _).mp ht
  rw [PBP.computeAC_empty _ _ (τ.depth_zero.mp hb),he.2.1] at ha
  cases Option.some.inj ha
  exact fun _ hz ↦ base_shape h ((depth_iff h ht).mp hb) hz

theorem exists_descent (hc : τ.computeAC wp = some ac) (hn : τ.depth ≠ 0) :
    ∃ υ, τ.IsDescent υ := by
  obtain ⟨b,ts,ht,he,hc,_⟩ := (PBP.computeAC_spec _ _ _).mp hc
  cases ts with
  | nil => exact (hn ht.symm).elim
  | cons t ts =>
    change t = τ at he
    subst t
    exact ⟨_,hc.1⟩

/-- Strip only the two sign twists. In particular the marked input
to the lift itself is retained. -/
theorem step_unmark {p : Signs} {e f : Fin 2} {z : ℤ × ILS}
    (hz : z ∈ AC.step ac γ p.1 p.2 e f) :
    ∃ u ∈ ac, ∃ X Y : ILS, X.unmark = ILS.unmark u.2 ∧ Y ∈ runLift X γ p ∧
      ILS.unmark z.2 = Y.unmark := by
  let pre := if γ = .C ∨ γ = .M then
    if f = 1 then ac.twistBD (-1) (-1) else ac else ac
  have hpre : ∀ w ∈ pre, ∃ u ∈ ac, ILS.unmark w.2 = ILS.unmark u.2 := by
    intro w hw
    unfold pre at hw
    split_ifs at hw
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      exact ⟨u,hu,unmark_det _⟩
    all_goals exact ⟨w,hw,rfl⟩
  let L := pre.thetaLift γ p.1 p.2
  have hpost : ∃ r ∈ L, ILS.unmark z.2 = ILS.unmark r.2 := by
    change z ∈ (if (γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) ∧ e = 1 then
      L.twistBD 1 (-1) else L) at hz
    split at hz
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      exact ⟨r,hr,ILS.unmark_twist _ (Or.inl rfl) (Or.inr rfl)⟩
    · exact ⟨z,hz,rfl⟩
  obtain ⟨r,hr,he⟩ := hpost
  obtain ⟨w,hw,hw'⟩ := List.mem_flatMap.mp hr
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hw'
  obtain ⟨u,hu,he'⟩ := hpre w hw
  exact ⟨u,hu,w.2,Y,he',hy,he⟩

theorem step_shape (h : OrbitInput (x :: dp) τ.γ)
    (ht : (τ,wp) ∈ extended (x :: dp) τ.γ) (hl : τ.γ.IsLiftFrom δ)
    (ha : ∀ u ∈ ac, ILS.ValidFor u.2 δ ∧ HasShape (ILS.unmark u.2) (bvCols dp δ))
    (e f : Fin 2) :
    ∀ z ∈ AC.step ac τ.γ τ.signature.1 τ.signature.2 e f,
      HasShape (ILS.unmark z.2) (bvCols (x :: dp) τ.γ) := by
  intro z hz
  obtain ⟨u,hu,X,Y,hx,hy,he⟩ := step_unmark (p := τ.signature) hz
  have hs := situation_bv h hl (ha u hu).1 (ha u hu).2
  rw [← hx] at hs
  rw [he]
  refine hs.lift_shape ?_ ?_ hy
  · rw [(bvCols_spec h).dimension]
    exact extended_dimension h ht
  · intro ho
    exact τ.signature_balanced (by cases eq : τ.γ <;> simp [eq, ordinary, oddFree] at ho ⊢)

theorem computeAC_shape (h : OrbitInput dp γ) (ht : (τ,wp) ∈ extended dp γ)
    (hc : τ.computeAC wp = some ac) :
    ∀ z ∈ ac, HasShape (ILS.unmark z.2) (bvCols dp γ) := by
  induction dp generalizing γ τ wp ac with
  | nil => exact base_compute_shape h ht (empty_depth h ht) hc
  | cons x dp ih =>
    by_cases hn : τ.depth = 0
    · exact base_compute_shape h ht hn hc
    obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
    obtain ⟨υ,hd⟩ := exists_descent hc hn
    have hl : τ.γ.IsLiftFrom υ.γ := hd.label.symm ▸ τ.isLiftFrom_nextType
    have hυ := descend_mem_extended ht hd
    rw [h.regular, List.tail_cons] at hυ
    rw [PBP.computeAC_step hd hn] at hc
    obtain ⟨prev,hprev,rfl⟩ := Option.map_eq_some_iff.mp hc
    have htail := (descent_labels hl).2.2 h.tail
    have hs := ih htail hυ hprev
    exact step_shape h ht hl
      (fun u hu ↦ ⟨(PBP.computeAC_valid_sign hprev u hu).1, hs u hu⟩) _ _

/-- End-to-end specification of every surviving summand, including its
Jordan orbit and the actual signature of its classical space. -/
theorem computeAll_orbit (h : OrbitInput dp γ)
    (hc : (τ,wp,some ac) ∈ computeAll dp γ) :
    ∀ z ∈ ac, ILS.ValidFor z.2 γ ∧
      sig (ILS.unmark z.2) = τ.classicalSpace.gradingSignature ∧
      diagram (cols (ILS.unmark z.2)) (sorted _) = bvDiagram h ∧
      ∀ i, (bvDiagram h).rowLens.count (i+1) =
        (value (ILS.unmark z.2) i).1 + (value (ILS.unmark z.2) i).2 := by
  obtain ⟨ht,ha⟩ := (mem_computeAll _ _ _ _ _).mp hc
  obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
  intro z hz
  have he := (computeAC_shape h ht ha z hz).diagram_eq (bvCols_spec h).sorted
  obtain ⟨hv,hs⟩ := PBP.computeAC_valid_sign ha z hz
  refine ⟨hv,?_,he,fun i ↦ ?_⟩
  · rw [unmark_sig] at hs
    rw [PBP.gradingSignature_eq]
    simpa [Prod.ext_iff] using hs
  · exact (congrArg (fun D : YoungDiagram ↦ D.rowLens.count (i+1)) he.symm).trans
      (row_count_diagram _ _)

end BMSZ.Orbit
