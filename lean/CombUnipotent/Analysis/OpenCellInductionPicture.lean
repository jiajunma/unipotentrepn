import CombUnipotent.Analysis.OpenCellInductionMap

/-!
# Restricting the completed averaging operator to the compact picture

The compact family of evaluations carries a single seminorm bound.
Consequently the majorants used for the smooth-space extension also
control every compact slice of the original open-cell calculation.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet

section
variable {X W E : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

theorem compact_family (e : X → W →L[ℂ] E)
    (h : Continuous fun z : W × X ↦ e z.2 z.1) {p : Seminorm ℂ E} (hp : Continuous p) :
    ∃ q : Seminorm ℂ W, Continuous q ∧ ∀ x w, p (e x w) ≤ q w := by
  let f := fun x ↦ p.comp (e x).toLinearMap
  have hb : BddAbove (Set.range f) := by
    rw [Seminorm.bddAbove_range_iff]
    intro w
    exact (isCompact_range (show Continuous fun x ↦ p (e x w) from
      hp.comp (h.comp (continuous_const.prodMk continuous_id)))).bddAbove
  refine ⟨⨆ x, f x,?_,fun x w ↦ (le_ciSup hb x) w⟩
  have hc := isCompact_univ.continuous_sSup (f := fun w x ↦ p (e x w)) (hp.comp h)
  simp only [Set.image_univ] at hc
  change Continuous fun w ↦ (⨆ x, f x) w
  simp_rw [Seminorm.iSup_apply hb]
  exact hc

end

variable {G H Y E F W X : Type*} [Group G] [Group H] [TopologicalSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

/-- The compact restriction of the induced sections determines them. -/
structure Picture (M : Model H Y F W χ ρ) (X : Type*) [TopologicalSpace X] where
  base : X → Y
  eval : Continuous fun z : W × X ↦ M.fib.ev (base z.2) z.1
  detect : ∀ w : fixed M.δ, (∀ x, M.fib.ev (base x) w.val = 0) → w = 0

namespace Picture
variable (K : Picture M X)

def ev (x : X) : fixed M.δ →L[ℂ] E := (M.fib.ev (K.base x)).comp (fixed M.δ).subtypeL

theorem continuous_ev : Continuous fun z : fixed M.δ × X ↦ K.ev z.2 z.1 :=
  K.eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

def restrict (f : F) (g : G) (x : X) : ℂ := M.value f (M.a g⁻¹ (K.base x))

variable [MeasurableSpace G] {μ : Measure G} (d : Extension μ M)

theorem weighted_eq (v : E) (f : F) (x : X) (g : G) :
    weighted χ (K.restrict f) (fun g ↦ ρ g v) x g =
      M.fib.ev (K.base x) (M.δ g (d.ι (pureTensor v f))) := by
  rw [d.pure,M.elementary_eval,weighted,scalar,restrict,inv_inv]

omit [MeasurableSpace G] in
theorem continuous_weighted [TopologicalSpace G] (hc : ∀ w, Continuous (fun g ↦ M.δ g w))
    (v : E) (f : F) :
    Continuous (fun z : G × X ↦ weighted χ (K.restrict f) (fun g ↦ ρ g v) z.2 z.1) := by
  simp only [weighted,scalar,restrict,inv_inv]
  have h := K.eval.comp ((hc (M.elementary v f)).comp continuous_fst |>.prodMk
    (continuous_snd (X := G) (Y := X)))
  simpa only [Function.comp_def,M.elementary_eval] using h

include d in
theorem dominated [CompactSpace X] (v : E) (f : F) :
    Dominated μ (weighted χ (K.restrict f) (fun g ↦ ρ g v)) := by
  refine ⟨fun x ↦ ?_,fun p hp ↦ ?_⟩
  · rw [funext (K.weighted_eq d v f x)]
    exact (M.fib.ev (K.base x)).continuous.comp_stronglyMeasurable
      (d.bound.measurable (pureTensor v f))
  · obtain ⟨r,hr,h⟩ := compact_family (fun x ↦ M.fib.ev (K.base x)) K.eval hp
    obtain ⟨a,s,ha,_,_,hs⟩ := d.bound.bound r hr
    refine ⟨_,ha.mul_const (s (pureTensor v f)),fun x g ↦ ?_⟩
    rw [K.weighted_eq d]
    exact (h x _).trans (hs g _)

variable [CompactSpace X] [MeasurableMul G] [μ.IsMulLeftInvariant] [SigmaFinite μ]
  [IsUniformAddGroup E] [T2Space E] [CompleteSpace E]
  [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]

theorem average_eq (v : E) (f : F) (x : X) :
    (K.dominated d v f).average x = K.ev x (d.map (pureTensor v f)) := by
  apply ((K.dominated d v f).summable x).represents.unique
  rw [show weighted χ (K.restrict f) (fun g ↦ ρ g v) x =
    fun g ↦ (χ g * M.value f (M.a g (K.base x))) • ρ g v from by
      funext g
      simp only [weighted,scalar,restrict,inv_inv]]
  exact d.formula v f (K.base x)

end Picture
end BMSZ.Analysis.OpenCell.Induction
