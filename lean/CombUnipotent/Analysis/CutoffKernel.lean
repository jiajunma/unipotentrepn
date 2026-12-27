import CombUnipotent.Analysis.CutoffGrowth

/-!
# Vector-valued sections and Construction (7.18)

In the compact model the coefficient is an iterated integral. The inner
pairing is evaluated on the values of two vector-valued sections. This
permits cutoffs on either side without restricting to pure tensors.
-/

noncomputable section
namespace BMSZ.Analysis.Cutoff

open MeasureTheory Filter Function
open scoped Topology

variable {G K E F : Type*} [MeasurableSpace K] [MeasurableSpace G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {dg : Measure G} {dk : Measure K}

/-- The compact realization and the pointwise matrix coefficient bound.
The seminorms are on the two coefficient spaces, before passage to sections. -/
structure CompactModel (dk : Measure K) (G E F : Type*) [MeasurableSpace G]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] where
  action : G → Change dk
  ρ : G → K → ℂ
  measρ : Measurable (uncurry ρ)
  intρ : ∀ g, Integrable (ρ g) dk
  B : G → E →ₗ[ℂ] F →ₗ[ℂ] ℂ
  U : G → ℝ
  measU : Measurable U
  nonneg : ∀ g, 0 ≤ U g
  p : Seminorm ℂ E
  q : Seminorm ℂ F
  bound : ∀ g x y, ‖B g x y‖ ≤ U g * p x * q y

variable (C : CompactModel dk G E F)

/-- The first section is evaluated after the compact change of argument. -/
def CompactModel.kernel (x : K → E) (y : K → F) (g : G) (k : K) : ℂ :=
  C.ρ g k * C.B g (x ((C.action g).move k)) (y k)

def CompactModel.pair (dg : Measure G) (x : K → E) (y : K → F) : ℂ :=
  average dg dk (C.kernel x y)

variable [TopologicalSpace K] {Ω : Set K} (u : Exhaustion Ω)
  {X X₀ : Submodule ℂ (K → E)} {Y Y₀ : Submodule ℂ (K → F)}

def Exhaustion.trim (n : ℕ) (x : K → E) (k : K) := (u.η n k : ℂ) • x k

/-- External regularity facts for the chosen spaces of full and test sections.
No density statement is required. -/
structure Sections (p : Seminorm ℂ E) (X X₀ : Submodule ℂ (K → E)) : Prop where
  sub : X₀ ≤ X
  regular : ∀ x ∈ X, Continuous fun k ↦ p (x k)
  closed : ∀ n x, x ∈ X → u.trim n x ∈ X
  supported : ∀ x ∈ X, tsupport x ⊆ Ω → x ∈ X₀

variable {u} {p : Seminorm ℂ E} {x : K → E} {y : K → F}

omit [MeasurableSpace K] in
theorem Sections.test (h : Sections u p X X₀) (n : ℕ) (hx : x ∈ X) : u.trim n x ∈ X₀ :=
  h.supported _ (h.closed n x hx) (u.support_cut n (x := x) (fun _ ↦ rfl))

theorem CompactModel.cut_right (n : ℕ) (g : G) (k : K) :
    C.kernel x (u.trim n y) g k = (u.η n k : ℂ) * C.kernel x y g k := by
  simp only [kernel,Exhaustion.trim,map_smul,smul_eq_mul]
  ring

theorem CompactModel.cut_left (n : ℕ) (g : G) (k : K) :
    C.kernel (u.trim n x) y g k = (u.η n ((C.action g).move k) : ℂ) * C.kernel x y g k := by
  simp only [kernel,Exhaustion.trim,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable [CompactSpace K]

omit [MeasurableSpace K] in
theorem Sections.bounded (h : Sections u p X X₀) (hx : x ∈ X) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k, p (x k) ≤ A := by
  obtain ⟨A,hA⟩ := (isCompact_range (h.regular x hx)).bddAbove
  exact ⟨max A 0, le_max_right .., fun k ↦ (hA (Set.mem_range_self k)).trans (le_max_left ..)⟩

variable {C}

theorem CompactModel.dominates
    (ho : Integrable (fun g ↦ C.U g * spherical dk (C.ρ g)) dg)
    (hm : Measurable (uncurry (C.kernel x y)))
    (sx : Sections u C.p X X₀) (sy : Sections u C.q Y Y₀)
    (hx : x ∈ X) (hy : y ∈ Y) : ∃ φ, Dominates dg dk φ (C.kernel x y) := by
  obtain ⟨A,hA,hx'⟩ := sx.bounded hx
  obtain ⟨B,_,hy'⟩ := sy.bounded hy
  refine ⟨fun g k ↦ (A*B)*C.U g * ‖C.ρ g k‖, hm, ?_, ?_, ?_⟩
  · intro g k
    rw [kernel,norm_mul]
    calc
      _ ≤ ‖C.ρ g k‖ * (C.U g * C.p (x ((C.action g).move k)) * C.q (y k)) :=
        mul_le_mul_of_nonneg_left (C.bound g _ _) (norm_nonneg _)
      _ ≤ ‖C.ρ g k‖ * (C.U g * A * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left (hx' _) (C.nonneg g)) (hy' k)
          (apply_nonneg C.q _) (mul_nonneg (C.nonneg _) hA)) (norm_nonneg _)
      _ = _ := by ring
  · intro g
    exact (C.intρ g).norm.const_mul _
  · simp only [integral_const_mul, mul_assoc]
    simpa only [spherical, mul_assoc] using ho.const_mul (A*B)

end BMSZ.Analysis.Cutoff
