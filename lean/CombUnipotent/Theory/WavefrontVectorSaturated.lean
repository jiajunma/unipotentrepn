import CombUnipotent.Theory.WavefrontVectorMatrix

/-! # Recovering every normalized function in the induced picture -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

variable {E V W : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ E]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W] [T2Space W]
  {ρ : A.G →* (E →L[ℂ] E)} {M : Induction.Model U.G U.G V W 1 ρ}
  (u : F.Coordinates k) {ψ : u.frame.native.large →* ℂ}
  {I Y₀ V₀ : Type} [TopologicalSpace Y₀] [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  {pr : U.G → Y₀} {C : Bundle pr I V₀}

set_option maxHeartbeats 1200000 in
theorem vector_of_saturated (d : Induction.Extension A.dg M)
    (hs : Saturated d C u.frame.native.W.small.subtype (smallCharacter u ψ))
    (hl : ∀ g y, M.a g y = u.frame.embedding g⁻¹ * y)
    (hr : ∀ g y, M.b g y = y * g) (hc : ∀ i, Continuous (C.lift i))
    (hm : ∀ i, ContDiff ℝ ∞ (graph (NativeCoordinates.action u.second.e) ∘ C.lift i))
    (hw : Regular U.native.K.subtype {d | Direction d} M.target)
    (ht : ∀ x, Continuous fun g ↦ M.target g x) :
    Nonempty (VectorSection u ψ ρ (Sections.induced U M.δ M.target)) := by
  let ev (t) := (M.fib.ev t).comp (fixed M.δ).subtypeL
  have right (g t y) : ev t (M.target g y) = ev (t * g) y := by
    change M.fib.ev t (M.R g y.val) = M.fib.ev (t * g) y.val
    rw [M.rightW,hr]
  refine ⟨⟨ev,fun x y h ↦ Subtype.ext (M.fib.separate _ _ h),right,?_,?_⟩⟩
  · change ∀ w : fixed M.δ, Normalized u ψ ρ (fun t ↦ ev t w)
    intro w
    refine ⟨fun l n ↦ ?_,(hs.sections w).character,fun g y ↦ ?_⟩
    · have h := coefficient_order (Y := Sections.induced U M.δ M.target) hw ht w
        (l.comp (ev 1)) n
      change Extension.order {d | Direction d} (fun g ↦ l (ev 1 (M.target g w))) n at h
      simp only [right,one_mul] at h
      exact h
    · change ρ g (M.fib.ev (u.frame.embedding g⁻¹ * y) w.val) = M.fib.ev y w.val
      simpa only [hl,MonoidHom.one_apply,one_smul] using (hs.sections w).equivariant g y
  · intro f h
    obtain ⟨z,hz⟩ := hs.full f ⟨fun i l ↦ h.chart l (hc i) (hm i),h.small,fun g y ↦ by
      simpa only [hl,MonoidHom.one_apply,one_smul] using h.middle g y⟩
    exact ⟨d.map z,hz⟩

end BMSZ.Theory.WavefrontRow
