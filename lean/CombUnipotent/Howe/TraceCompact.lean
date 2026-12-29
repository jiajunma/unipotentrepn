import CombUnipotent.Howe.TraceCoadjoint

/-!
# Finitely many translates on a compact frequency set

Away from the common real zeros a nonzero trace symbol suffices.
At a common zero a single group translate reaches the prescribed
open ball. A finite list of translates works over a compact set.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open scoped Classical

variable {ι : Type} [Fintype ι] {S : ClassicalGroup}
  (b : Module.Basis ι ℝ (real S.space))

omit [Fintype ι] in
theorem continuous_letters (w : Fin m → ι) :
    Continuous (fun f : ι → ℂ ↦ letters f m w) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    simp only [letters]
    exact (continuous_apply _).mul (ih _)

theorem continuous_symbol (c : ℂ) (m : ℕ) :
    Continuous (fun ξ : ι → ℝ ↦ symbol S.sig b ξ c m) := by
  unfold symbol traceWords
  apply continuous_finsetSum
  intro w _
  have h : Continuous (fun ξ : ι → ℝ ↦ fun j ↦ c * (ξ j : ℂ)) :=
    continuous_pi fun j ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply j))
  simp only [smul_eq_mul]
  exact continuous_const.mul ((continuous_letters w).comp h)

theorem continuous_coaction (g : S.G) : Continuous (coaction b g) := by
  exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_apply j).mul continuous_const

theorem compact_frequency {K : Set (ι → ℝ)} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ J : Finset S.G, ∀ ξ ∈ K,
      (∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank ℂ S.V ∧ symbol S.sig b ξ c m ≠ 0) ∨
      ∃ g ∈ J, ‖coaction b g ξ‖ < ε := by
  let U := {ξ : ι → ℝ | ∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank ℂ S.V ∧ symbol S.sig b ξ c m ≠ 0}
  have hu : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    rintro ξ ⟨m,hm,hb,h⟩
    exact ⟨{η | symbol S.sig b η c m ≠ 0}, fun _ hy ↦ ⟨m,hm,hb,hy⟩,
      isOpen_ne_fun (continuous_symbol b c m) continuous_const,h⟩
  let A (g : S.G) := U ∪ {ξ | ‖coaction b g ξ‖ < ε}
  have ha (g) : IsOpen (A g) :=
    hu.union (isOpen_lt (continuous_coaction b g).norm continuous_const)
  have hs : K ⊆ ⋃ g, A g := by
    intro ξ _
    by_cases h : ξ ∈ U
    · exact Set.mem_iUnion.mpr ⟨1,Or.inl h⟩
    obtain ⟨g,hg⟩ := contract_small b (ξ := ξ) hc
      (fun m hm hb ↦ by_contra fun hn ↦ h ⟨m,hm,hb,hn⟩) he
    exact Set.mem_iUnion.mpr ⟨g,Or.inr hg⟩
  obtain ⟨J,hJ⟩ := hk.elim_finite_subcover A ha hs
  refine ⟨J,fun ξ hξ ↦ ?_⟩
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hJ hξ)
  obtain ⟨hj,ha⟩ := Set.mem_iUnion.mp hg
  exact ha.imp_right fun h ↦ ⟨g,hj,h⟩

end BMSZ.Howe.Scale
