import CombUnipotent.MYD.FibreSpan

/-! # The good orbit fibres of (9.30)

The corrected formulas (9.31) and (9.32) and the program act on the same
free group. Their restrictions to a good descent agree, with no condition
on the signs or multiplicities of the coefficients.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult Theta

variable {s : Kind} {xs : DualPart} {p q : Signs} {v : MarkedCycle}
  {γ : RootType} {E : ILS}

def ordinaryFormula (γ : RootType) (xs : DualPart) (q p : Signs) :
    MarkedCycle →ₗ[ℤ] MarkedCycle :=
  let δ := q.1 + q.2 - xs.tail.sum
  if γ = .C ∨ γ = .M then cm γ (γ.cmExponent (intPair q)) δ (diagonal xs)
  else bdCorrected γ p.1 p.2 (δ/2)

/-- Corrected combinatorial lift from q to p over the target column list xs. -/
def formula (s : Kind) (xs : DualPart) (q p : Signs) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  match s with
  | .B => ordinaryFormula .Bplus xs q p
  | .C => ordinaryFormula .C xs q p
  | .D => ordinaryFormula .D xs q p
  | .M => ordinaryFormula .M xs q p
  | .Cstar | .Dstar => starTheta s xs p (q.1 + q.2 - xs.tail.sum)

/-- The implemented lift at a fixed target signature. -/
def liftMap (s : Kind) (p : Signs) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  match s with
  | .B => linearTheta .Bplus p.1 p.2
  | .C => linearTheta .C p.1 p.2
  | .D => linearTheta .D p.1 p.2
  | .M => linearTheta .M p.1 p.2
  | .Cstar | .Dstar => starLift s p

theorem formula_ordinary (γ : RootType) (xs : DualPart) (q p : Signs) :
    formula (ordinary γ) xs q p = ordinaryFormula γ xs q p := by cases γ <;> rfl

theorem liftMap_ordinary (γ : RootType) (p : Signs) :
    liftMap (ordinary γ) p = linearTheta γ p.1 p.2 := by cases γ <;> rfl

theorem ordinaryFormula_good (h : Situation (ordinary γ) xs E.unmark)
    (ht : MYD.Typed (ordinary γ).dual E) (hp : p.1 + p.2 = xs.sum)
    (hr : RowOK (ordinary γ) p) :
    ordinaryFormula γ xs (sig E.unmark) p (generator E) =
      linearTheta γ p.1 p.2 (generator E) := by
  rw [ordinaryFormula, sig_total]
  split
  · next hm =>
    have he : p.1 = p.2 := by
      rcases hm with rfl|rfl <;> exact hr
    have hp' : p = eqPair (xs.sum/2) := Prod.ext (by dsimp [eqPair]; omega)
      (by dsimp [eqPair]; omega)
    rw [hp']
    have hc := cm_good hm h ht
    rw [unmark_sig] at hc
    exact hc.symm
  · next hn =>
    have ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D := by cases γ <;> simp_all
    obtain ⟨hd,hh⟩ := bd_good ho h p.1 p.2
    unfold defect at hd hh
    rw [hd] at hh ⊢
    simpa [bdCorrected,bdWith] using congrArg (fun f : MarkedCycle →ₗ[ℤ] MarkedCycle ↦
      f (generator E)) hh

theorem ordinaryFormula_target (h : Situation (ordinary γ) xs E.unmark)
    (ht : MYD.Typed (ordinary γ).dual E) (hp : p.1 + p.2 = xs.sum)
    (hr : RowOK (ordinary γ) p) :
    ordinaryFormula γ xs (sig E.unmark) p (generator E) ∈ fibreSpan (ordinary γ) xs p := by
  rw [ordinaryFormula, sig_total]
  split
  · next hm =>
    have he : p.1 = p.2 := by rcases hm with rfl|rfl <;> exact hr
    have hp' : p = eqPair (xs.sum/2) := Prod.ext (by dsimp [eqPair]; omega)
      (by dsimp [eqPair]; omega)
    rw [hp']
    have hh : Partition false xs := by rcases hm with rfl|rfl <;> exact h.part
    exact cm_target hm ht hh h.shape _
  · next hn =>
    have ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D := by cases γ <;> simp_all
    have hd := (bd_good ho h p.1 p.2).1
    unfold defect at hd
    have hs : HasShape E.unmark (DualPart.addFirst (2*0) xs.tail) := by
      have hy : HasShape E.unmark (DualPart.momentDescent xs (cols E.unmark).sum) := h.shape
      rw [DualPart.momentDescent,hd] at hy
      exact hy
    rw [hd]
    rcases bdCorrected_target ho ht h.part.sorted hs hp with hz|hy
    · change bdCorrected γ p.1 p.2 0 (generator E) ∈ _
      rw [hz]
      exact Submodule.zero_mem _
    · exact fibreSpan_mem hy

theorem formula_generator (h : Situation s xs E.unmark) (ht : MYD.Typed s.dual E)
    (hp : p.1+p.2 = xs.sum) (hr : RowOK s p) :
    formula s xs (sig E.unmark) p (generator E) = liftMap s p (generator E) ∧
      formula s xs (sig E.unmark) p (generator E) ∈ fibreSpan s xs p := by
  have ord (γ : RootType) (he : s = ordinary γ) :
      formula s xs (sig E.unmark) p (generator E) = liftMap s p (generator E) ∧
      formula s xs (sig E.unmark) p (generator E) ∈ fibreSpan s xs p := by
    subst s
    rw [formula_ordinary, liftMap_ordinary]
    exact ⟨ordinaryFormula_good h ht hp hr, ordinaryFormula_target h ht hp hr⟩
  have st (hq : quaternionic s) :
      starTheta s xs p ((cols E.unmark).sum - xs.tail.sum) (generator E) = starLift s p (generator E) ∧
      starTheta s xs p ((cols E.unmark).sum - xs.tail.sum) (generator E) ∈ fibreSpan s xs p := by
    refine ⟨starTheta_good hq h ht hp hr, ?_⟩
    rw [starTheta_good hq h ht hp hr]
    rcases starLift_target hq h hp with hz|hy
    · rw [hz]; exact Submodule.zero_mem _
    · exact fibreSpan_mem hy
  cases s with
  | B => exact ord .Bplus rfl
  | C => exact ord .C rfl
  | D => exact ord .D rfl
  | M => exact ord .M rfl
  | Cstar | Dstar => rw [formula, sig_total]; exact st rfl

/-- Both target membership and agreement with the program on the whole
fibre, including virtual combinations. -/
theorem formula_good (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hp : p.1+p.2 = xs.sum) (hr : RowOK s p)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    formula s xs q p v = liftMap s p v ∧ formula s xs q p v ∈ fibreSpan s xs p := by
  unfold fibreSpan at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨E,ht,he,hq,rfl⟩ := hv
    have hu := (he.size (h.descent hs).sorted).trans h.descent_size
    have hd : Situation s xs E.unmark := by
      refine ⟨hs,ht.signed,?_,?_⟩
      · rw [hu]; exact h
      · rw [hu]; exact he
    subst q
    exact formula_generator hd ht hp hr
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add,map_add]
    exact ⟨congrArg₂ (· + ·) ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  | smul c a _ ha =>
    rw [map_zsmul,map_zsmul]
    exact ⟨congrArg (c • ·) ha.1, Submodule.smul_mem _ _ ha.2⟩

end BMSZ.Orbit.MYD
