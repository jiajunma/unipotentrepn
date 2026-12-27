import CombUnipotent.Analysis.IntegralLeviBasis

/-! # Diagonal bases for coinvariants and simultaneous sign spaces -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}

variable [Fintype ι] (B : Module.Basis ι ℂ Y)
omit [FiniteDimensional ℂ Y]

omit [Fintype ι] in
theorem diagonal_coord {T : Module.End ℂ Y} {a : ι → ℂ}
    (h : ∀ i, T (B i) = a i • B i) (i) (x : Y) :
    B.coord i (T x) = a i * B.coord i x := by
  have he : B.coord i ∘ₗ T = a i • B.coord i := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    by_cases hj : j = i
    · rw [hj]
    simp [Module.Basis.coord_apply,Module.Basis.repr_self,hj]
  exact DFunLike.congr_fun he x

theorem diagonal_quotient {ρ : G →* Module.End ℂ Y} {a : ι → G → ℂ}
    (h : ∀ i g, ρ g (B i) = a i g • B i)
    {S : ι → Prop} (hs : ∀ i, S i ↔ ∀ g, a i g = 1) :
    ∃ Q : Module.Basis (Subtype S) ℂ (Y ⧸ moving ρ),
      ∀ i, Q i = (moving ρ).mkQ (B i.val) := by
  let f (i : Subtype S) := (moving ρ).mkQ (B i.val)
  have hk (i : Subtype S) : moving ρ ≤ LinearMap.ker (B.coord i.val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,x,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,diagonal_coord B (a := fun i ↦ a i g)
      (fun j ↦ h j g), (hs _).mp i.prop g,one_mul,sub_self]
  have hi : LinearIndependent ℂ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he : ∑ j : Subtype S, c j • B j.val ∈ moving ρ := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (moving ρ).mkQ _ = 0
      rw [map_sum]
      simp only [map_smul]
      exact hc
    have hh := LinearMap.mem_ker.mp (hk i he)
    rw [map_sum,Finset.sum_eq_single i] at hh
    · simpa [Module.Basis.coord_apply,Module.Basis.repr_self] using hh
    · intro j _ hj
      simp [Module.Basis.coord_apply,Module.Basis.repr_self,show j.val ≠ i.val from
        fun he ↦ hj (Subtype.ext he)]
    simp
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    intro y _
    obtain ⟨x,rfl⟩ := (moving ρ).mkQ_surjective y
    rw [← B.sum_repr x,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hu : S i
    · exact Submodule.subset_span ⟨⟨i,hu⟩,rfl⟩
    rw [hs] at hu
    push Not at hu
    obtain ⟨g,hg⟩ := hu
    have hm := diff_mem ρ g (T := ⊤) (y := B i) Submodule.mem_top
    rw [h,show a i g • B i - B i = (a i g - 1) • B i from by rw [sub_smul,one_smul]] at hm
    have hz := (moving ρ).smul_mem (a i g - 1)⁻¹ hm
    rw [inv_smul_smul₀ (sub_ne_zero.mpr hg)] at hz
    rw [show (moving ρ).mkQ (B i) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
    exact Submodule.zero_mem _
  exact ⟨Module.Basis.mk hi hsp,fun _ ↦ Module.Basis.mk_apply _ _ _⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
