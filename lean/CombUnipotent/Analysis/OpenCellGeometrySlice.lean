import CombUnipotent.Analysis.OpenCellGeometryFlag

/-! # Reducing the fiber tests to the compact transversal and a single evaluation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Topology

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

variable {X : Type*} [TopologicalSpace X]

/-- Restriction is injective as soon as vanishing descends through the
stabilizer and the compact slice meets every orbit. -/
def picture_of_slice [TopologicalSpace G] {Y₀ : Type*} [TopologicalSpace Y₀]
    {a : G → Y₀ → Y₀} {t : G → ℝ}
    (pr : Y → Y₀) (ha : ∀ g y, pr (M.a g y) = a g (pr y))
    (S : Slice a t X) (base : X → Y) (hb : ∀ x, pr (base x) = S.base x)
    (he : Continuous fun z : W × X ↦ M.fib.ev (base z.2) z.1)
    (hv : ∀ y y' w, pr y = pr y' → M.fib.ev y w = 0 → M.fib.ev y' w = 0) :
    Picture M X where
  base := base
  eval := he
  detect w hw := by
    apply Subtype.ext
    apply M.fib.separate
    intro y
    obtain ⟨⟨g,x⟩,hx⟩ := S.quotient.surjective (pr y)
    change a g (S.base x) = pr y at hx
    have h₁ (u : Y₀) : a 1 u = u := by
      obtain ⟨⟨h,v⟩,rfl⟩ := S.quotient.surjective u
      rw [S.mul,mul_one]
    have h₀ : pr (base x) = pr (M.a g⁻¹ y) := by
      rw [ha,hb,← hx,S.mul,mul_inv_cancel,h₁]
    change M.fib.ev y w.val = M.fib.ev y 0
    rw [← w.prop g⁻¹,M.fib.action,hv _ _ _ h₀ (hw x),map_zero,map_zero]

theorem Picture.dense_of_one (K : Picture M X) (y : Y)
    (h : DenseRange (fun w : fixed M.δ ↦ M.fib.ev y w.val))
    (hr : ∀ x, ∃ k, M.b k (K.base x) = y) (x) : DenseRange (K.ev x) := by
  obtain ⟨k,hk⟩ := hr x
  intro v
  apply closure_mono _ (h v)
  rintro _ ⟨w,rfl⟩
  refine ⟨M.target k w,?_⟩
  change M.fib.ev (K.base x) (M.R k w.val) = M.fib.ev y w.val
  rw [M.rightW,hk]

end BMSZ.Analysis.OpenCell.Induction
