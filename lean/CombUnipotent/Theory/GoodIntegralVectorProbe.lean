import CombUnipotent.Theory.GoodIntegralVectorModel

/-! # The scalar seminorms of the model equal the actual vector graph seminorms -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}
  {G F : Type} [Group G] [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] {ρ : G → E →L[ℂ] E}
attribute [local instance] uniform

variable (M : Induction.Model H H F (graph E D S θ) 1 ρ)
  (he : ∀ y w, M.fib.ev y w = w.val [] y)
  (hd : ∀ d ∈ D, Direction d)

def axes (hd : ∀ d ∈ D, Direction d) (v : List ↥D) : List (Axis H) :=
  v.map fun d ↦ ⟨d.val,hd _ d.prop⟩

include he in
omit [IsTopologicalGroup H] [T2Space E] in
theorem scalar_jet (z : graph E D S θ) (l : E →L[ℂ] ℂ) (v : List ↥D) (y : H) :
    Profile.jet (axes hd v) (Profile.sample M z l) y = l (z.val v y) := by
  induction v generalizing y with
  | nil =>
    change l (M.fib.ev y z) = _
    rw [he]
  | cons d v ih =>
    change Profile.jet (⟨d.val,hd _ d.prop⟩ :: axes hd v) _ _ = _
    rw [Profile.jet]
    simp only [ih]
    exact (z.prop.2 v d l y).deriv

variable (A : Exhaustion H)

def probes (i : List ↥D × ℕ × Projective.Index E) : Probe M A.X where
  base := A.sample i.2.1
  continuous := A.continuous _
  values z := by
    simp only [he]
    exact (z.val []).continuous.comp (A.continuous _)
  directions := axes hd i.1
  p := i.2.2.val
  hp := i.2.2.prop

omit [IsTopologicalGroup H] [T2Space E] in
theorem probe_topology : Profile.CompactOpen M (probes M he hd A) := by
  refine ⟨seminorms A,topology A,?_⟩
  rintro ⟨w,n,p⟩ z
  let q := compactNorm p (A.sample n)
  let V (j : A.X × Profile.Polar p.val) := ‖j.2.ev (z.val w (A.sample n j.1))‖
  have hb (k) : p.val (z.val w (A.sample n k)) ≤ q (z.val w) := by
    unfold q
    rw [compactNorm_value p _ (A.continuous n)]
    exact le_ciSup
      (isCompact_range (p.prop.comp ((z.val w).continuous.comp (A.continuous n)))).bddAbove k
  have hu (j) : V j ≤ q (z.val w) := (j.2.bound _).trans (hb j.1)
  change q (z.val w) = ⨆ j : A.X × Profile.Polar p.val,
    ‖Profile.jet (axes hd w) (Profile.sample M z j.2.ev) (A.sample n j.1)‖
  simp only [scalar_jet M he]
  refine le_antisymm ?_ (Real.iSup_le hu (apply_nonneg _ _))
  have hv : BddAbove (Set.range V) := ⟨_,by rintro _ ⟨j,rfl⟩; exact hu j⟩
  unfold q
  rw [compactNorm_value p _ (A.continuous n)]
  apply Real.iSup_le _ (Real.iSup_nonneg (fun _ ↦ norm_nonneg _))
  intro k
  obtain ⟨l,hl⟩ := Profile.norming p.val p.prop (z.val w (A.sample n k))
  exact hl.symm.trans_le (le_ciSup hv (k,l))

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
