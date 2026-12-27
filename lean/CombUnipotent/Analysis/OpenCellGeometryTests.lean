import CombUnipotent.Analysis.OpenCellGeometryJets

/-! # Compact-open jet seminorms and simultaneous scalar decay -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}
  {P V Z X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  {A : G → V →L[ℝ] V} {q : P →L[ℂ] F}

/-- A test for the smooth compact-open topology. On the scalar side the
pullback of the derivative to the Cartan direction times the compact set
is a restriction of an ordinary Schwartz function in matrix coordinates. -/
structure JetChart (M : Model H Y F W χ ρ) (A : G → V →L[ℝ] V)
    (q : P →L[ℂ] F) (X Z : Type*) [TopologicalSpace X] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] where
  base : X → Y
  ev : ∀ w, Continuous (fun x ↦ M.fib.ev (base x) w)
  p : Seminorm ℂ E
  hp : Continuous p
  L : F →L[ℂ] F
  R : W →L[ℂ] W
  matched : Matched M L R
  D : P →L[ℂ] SchwartzMap ((V →L[ℝ] V) × Z) ℂ
  z : G → X → Z
  chart : ∀ g x f, M.value (L (q f)) (M.a g (base x)) = D f (A g,z g x)

namespace JetChart
variable (J : JetChart M A q X Z)

/-- Compact-open seminorm for one jet in one fiber seminorm. -/
def test : Seminorm ℂ W :=
  ⨆ x, J.p.comp ((M.fib.ev (J.base x)).comp J.R).toLinearMap

omit [IsTopologicalAddGroup P] in
theorem test_le (w : W) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, J.p (M.fib.ev (J.base x) (J.R w)) ≤ a) : J.test w ≤ a := by
  have hb : BddAbove (Set.range fun x ↦ J.p.comp
      ((M.fib.ev (J.base x)).comp J.R).toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro v
    exact (isCompact_range (J.hp.comp (J.ev (J.R v)))).bddAbove
  rw [test,Seminorm.iSup_apply hb]
  exact Real.iSup_le h ha

variable [ContinuousConstSMul ℂ F] (T : ι → JetChart M A q X Z)

omit [CompactSpace X] in
/-- A single scalar majorant for any finite collection of jets, with
arbitrarily high decay. Empty families and compacta are allowed. -/
theorem scalar_decay (hs : Function.Surjective q) (ho : IsOpenMap q) (s : Finset ι) :
    ∃ u : G → F → ℝ, (∀ g f, 0 ≤ u g f) ∧
      (∀ i ∈ s, ∀ g x f, ‖M.value ((T i).L f) (M.a g ((T i).base x))‖ ≤ u g f) ∧
      ∀ n : ℕ, ∃ r : Seminorm ℂ F, Continuous r ∧
        ∀ g f, u g f ≤ r f * (height A g ^ n)⁻¹ := by
  let v (i : s) g x f := M.value ((T i.val).L f) (M.a g ((T i.val).base x))
  let B (g : G) (f : F) := insert (0:ℝ) (Set.range fun u : s × X ↦ ‖v u.1 g u.2 f‖)
  have h (n : ℕ) : ∃ r : Seminorm ℂ F, Continuous r ∧
      ∀ g f, ∀ a ∈ B g f, a ≤ r f * (height A g ^ n)⁻¹ := by
    obtain ⟨r,hr,he⟩ := restriction_bound A q hs ho (fun i : s ↦ (T i.val).D)
      (fun i g x ↦ (A g,(T i.val).z g x)) (by
        intro i g x
        rw [Prod.norm_mk]
        exact le_max_left ..) v (fun i ↦ (T i.val).chart) n
    refine ⟨r,hr,fun g f a hm ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hm with rfl | ⟨⟨i,x⟩,rfl⟩
    · exact mul_nonneg (apply_nonneg _ _) (inv_nonneg.mpr (pow_nonneg (height_pos _ _).le _))
    · exact he i g x f
  obtain ⟨r,_,h₀⟩ := h 0
  have hb (g f) : BddAbove (B g f) := ⟨_,h₀ g f⟩
  refine ⟨fun g f ↦ sSup (B g f),
    fun g f ↦ le_csSup (hb g f) (Set.mem_insert _ _),?_,fun n ↦ ?_⟩
  · intro i hi g x f
    exact le_csSup (hb g f) (Set.mem_insert_of_mem _ ⟨(⟨i,hi⟩,x),rfl⟩)
  · obtain ⟨w,hw,he⟩ := h n
    exact ⟨w,hw,fun g f ↦ csSup_le (Set.insert_nonempty _ _) (he g f)⟩

end JetChart

end BMSZ.Analysis.OpenCell.Induction
