import CombUnipotent.MYD.CMDescentTotal
import CombUnipotent.MYD.BalancedTheta

/-! # Descent signatures on the support of the integral cycle (11.33)

The optional second signature occurs precisely at the d tail of the
descended painting. This uses the actual branches of (11.24).
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open SYD _root_.ILS _root_.ACResult DualPart FirstPrimitive
open scoped Classical
variable {dp : DualPart} {γ : RootType} {b : ℕ} {τ ρ : PBP} {w : PPSet}

/-- The integral descent cycle belongs to the required summand of (11.24),
including either of the two odd orthogonal labels. -/
theorem descent_cycle_mem (h : OrbitInput (b :: dp) γ)
    (ht : (τ,w) ∈ extended (b :: dp) γ) (k : τ.IsDescent ρ) :
    (ρ.cycle (w.descend γ)).realize ∈
      fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) ρ.signature := by
  obtain ⟨hi,hu⟩ := descent_input h ht k
  have hg := ((mem_extended _ _ _ _).mp ht).2.1
  have hl : γ.IsLiftFrom ρ.γ := by rw [← hg,k.label]; exact τ.isLiftFrom_nextType
  have hd : ordinary ρ.γ = ordinary γ.dualDescent := by
    rw [ordinary_dual]
    exact (descent_labels (dp := dp) hl).1
  apply mem_fibreSpan
  intro z hz
  obtain ⟨r,hr,rfl⟩ := (mem_realize (ρ.cycle_multiplicity _).1 z).mp hz
  rw [markedFibre_bv]
  exact ⟨_,(cycle_diagram hi hu hr).of_ordinary hd,(ρ.cycle_valid_sign _ r hr).2,
    by simp [realize]⟩

theorem balanced_depth (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (b :: dp) γ) (he : b = first dp) : τ.depth ≠ 0 := by
  intro hz
  have hh := (depth_iff h ht).mp hz
  have hb := h.head_pos
  cases dp with
  | nil => exact hb.ne' he
  | cons x dp =>
    have hp := h.tail.head_pos
    rcases hm with rfl|rfl <;> simp [orbitDim,oddDimension] at hh <;> omega

/-- The integral maps on a list realization, before testing survival. -/
theorem cmCut_realize (L : ACResult) (j : ℤ) (p : Bool) :
    cmCut (if p then (1,0) else (0,1)) j L.realize =
      ((L.cut p).cmAugment j 0).realize := by
  rw [cmCut,LinearMap.comp_apply,LinearMap.comp_apply,← realize_cut,
    ← realize_augment,← realize_T]
  simp only [cmAugment,ACResult.augment,ACResult.charTwistCM,List.map_map,Function.comp_def]

/-- The character and the augmentation cannot kill a nonzero truncated cycle. -/
theorem cmCut_nonzero (L : ACResult) (j : ℤ) (p : Bool) :
    cmCut (if p then (1,0) else (0,1)) j L.realize ≠ 0 ↔ (L.cut p).realize ≠ 0 := by
  have ht : Function.Injective (linearT j) := by
    have hi (v : MarkedCycle) : linearT j (linearT j v) = v :=
      LinearMap.congr_fun (linearT_squared j) v
    exact Function.LeftInverse.injective hi
  have ha : Function.Injective (linearAugment (0,0)) := by
    rw [Augment.linearAugment_eq]
    exact Finsupp.mapDomain_injective (Augment.markedPoint_injective _)
  rw [cmCut,LinearMap.comp_apply,LinearMap.comp_apply,← realize_cut]
  exact not_congr ((ht.comp ha).eq_iff' (by simp))

/-- For computed cycles the balanced lift really is (11.24) on the
untwisted descended input. The first selection bit necessarily vanishes. -/
theorem balanced_painting (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (b :: dp) γ) (k : τ.IsDescent ρ) (he : b = first dp) :
    w.epsilon = 0 ∧
      (τ.cycle w).realize = theta (b :: dp) γ (ρ.cycle (w.descend γ)).realize := by
  obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
  refine ⟨cm_tie_primitive h ht hm he,?_⟩
  rw [balanced_theta h hm he (descent_cycle_mem h ht k),balanced_formula,
    realize_perm (cm_split h ht hm k (balanced_depth h hm ht he) he),realize_append]
  exact congrArg₂ (· + ·) (cmCut_realize _ _ true).symm (cmCut_realize _ _ false).symm

/-- Exact survival of the two integral branches from the tail symbol. -/
theorem balanced_painting_cuts (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (b :: dp) γ) (k : τ.IsDescent ρ) (he : b = first dp) (j : ℤ) :
    let v := (ρ.cycle (w.descend γ)).realize
    cmCut (1,0) j v ≠ 0 ∧ (cmCut (0,1) j v ≠ 0 ↔ ρ.paperTailSymbol = some .d) := by
  obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
  obtain ⟨hi,hu⟩ := descent_input h ht k
  obtain ⟨z,hh,hz,hs⟩ := prop_11_16_image h ht hm k he
  obtain ⟨hp,hn⟩ := (prop_11_8_integral (cm_source_orthogonal hm k) hi hu).2 z hh hz
  rw [hz,Option.some.injEq]
  exact ⟨(cmCut_nonzero _ _ true).mpr (hp.mpr hs),(cmCut_nonzero _ _ false).trans hn⟩

/-- Equation (11.33), with an exact criterion for the second alternative. -/
theorem eq_11_33 (h : OrbitInput (b :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (b :: dp) γ) (k : τ.IsDescent ρ) (he : b = first dp) :
    let p := (ρ.signature.1 : ℤ)
    let q := (ρ.signature.2 : ℤ)
    descentSigns (τ.cycle w).realize = if ρ.paperTailSymbol = some .d then
      {(p-1,q),(p,q-1)} else {(p-1,q)} := by
  have hv := descent_cycle_mem h ht k
  obtain ⟨hp,hn⟩ := balanced_painting_cuts h hm ht k he (γ.cmExponent (intPair ρ.signature))
  rw [(balanced_painting h hm ht k he).2,balanced_theta h hm he hv,
    balanced_descentSigns hv,ite_eq_right hp]
  by_cases hd : ρ.paperTailSymbol = some .d
  · simp only [ite_eq_right (hn.mpr hd),hd,ite_true,Finset.singleton_union]
  · simp only [ite_eq_left (not_not.mp (mt hn.mp hd)),hd,ite_false,Finset.union_empty]

end BMSZ.Orbit.MYD
