import CombUnipotent.Analysis.IntegralCycleReflectionOutput

/-! # Equivariance and admissibility on the actual geometric orbit table -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta
open scoped Classical Fibres

universe u
variable {G V H W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {xs : DualPart}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType} {b : Kind}
  {ι : Type u} [Fintype ι]
  [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)
  (A : Indexed s (source D xs)) (J : Indexed (dualCover t) (orbitRanks C xs))
  {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {v : G → M →+ M}
  {d : Polarized.Compatible s v}
  (hr : Realizes C b) (hn : Normal s η) (hc : Correction s η)
  (hn' : Normal (dualCover t) ν) (hc' : Correction (dualCover t) ν)
  (hv : VacuumSquares s t D.gradingSignature C.gradingSignature)

section Reduced

variable [Module.Finite (Poly W) M] (ha : d.Algebraic)
  (hI : input D xs ≤ Module.annihilator (Poly W) M)
  {x : Module.End ℂ V} {z : ι → ℂ}

include ha hI

theorem geometric_fibre {Z : Type*} [AddCommGroup Z]
    (R : OrbitTable.{u,0} t xs Z) (j : Fin R.n) :
    geometric U c d (R.columns j) (R.fixes j) (R.weight j) =
      R.atPoint (U.target_compatible (c := c) v) j := by
  rw [← fibre_class U c ha hI (R.columns j) (R.fixes j) (R.weight j)]
  apply (R.weight j).equiv (LinearEquiv.refl ℂ _)
  intro l y
  obtain ⟨p,rfl⟩ := (multiple _ _).mkQ_surjective y
  rfl

include hv in
theorem over_point (hx : HasColumns x xs) (hz : z ∈ points C D xs β x)
    (L : Splitting d (C.momentRight D (β z)) b.dual η) :
    FibreAdmissible (U.target_compatible (c := c) v) x := by
  have he : C.momentLeft D (β z) = x := hz.1
  subst x
  apply output_admissible c.dual (c.polarized z) hx (fun n ↦ (hz.2 n).le)
    c.regular hv L (pointEquiv U c ha hI hx hz)
  intro k hk i m y
  have h : (t.rep k).conj (C.momentLeft D (β z)) = C.momentLeft D (β z) := by
    have h₀ := inverse_fixes hk
    rw [map_inv] at h₀
    exact ((t.rep k).conj.symm_apply_eq.mp h₀).symm
  have hi (j : Unit) : (t.rep ((fun _ ↦ k) j)).conj (C.momentLeft D (β z)) =
      C.momentLeft D (β z) := h
  have ht := point_intertwines U c ha hI hx hz (i := fun _ : Unit ↦ k) hi ()
    (U.partner c d m) y
  obtain ⟨p,rfl⟩ := (multiple _ _).mkQ_surjective y
  exact ht

include hr hn hc hn' hc' hv in
theorem pair_lift (hf : FibreData xs d) :
    ((table J).lift U c d,(J.table ν).lift U c d) ∈
      paired (dualCover t) (orbitRanks C xs) b ν := by
  let O := orbitRanks C xs
  let R := table.{u} J
  let S := J.table.{u} ν
  have := U.target_finite (c := c) ha
  have ht := U.target_algebraic (c := c) v
  rw [OrbitTable.lift,OrbitTable.lift]
  apply pair_sum (Finset.univ : Finset (Fin (Fintype.card O.points)))
  intro j _
  let i := Indexed.enum O j
  by_cases h : (points C D xs β (O.matrix i)).Nonempty
  · obtain ⟨a,z,hz,hy⟩ := incident_exists c hr (J.slice i) (O.column i i.prop) (J.fits i) h
    have hy' : FibreAdmissible d (C.momentRight D (β z)) := by rw [hy]; exact hf a
    obtain ⟨L⟩ := splitting (hr.dual c.dual) (C.momentRight_mem_p D c.dual _ (c.polarized z))
      ((MomentTangent.source_columns (show HasColumns (C.momentLeft D (β z)) xs from
        hz.1.symm ▸ O.column i i.prop) (fun n ↦ (hz.2 n).le) c.regular).nilpotent)
      hn hc ha hy'
    have hh := over_point U c hv ha hI (O.column i i.prop) hz L
    obtain ⟨B⟩ := splitting hr (J.slice i) (O.column i i.prop).nilpotent hn' hc' ht hh
    erw [geometric_fibre U c ha hI (table J) j,geometric_fibre U c ha hI (J.table ν) j,
      atPoint J ht,J.table_term]
    erw [split_both J ht hr _ B]
    exact (paired (dualCover t) O b ν).sum_mem (fun l _ ↦ AddSubmonoid.subset_closure
      ⟨i,B.e l,B.mark l,B.fits l,B.typed l,⟨B.read l⟩,rfl⟩)
  have hR : ¬(points C D xs β (R.x j)).Nonempty := h
  have hS : ¬(points C D xs β (S.x j)).Nonempty := h
  rw [geometric,dite_eq_right hR,geometric,dite_eq_right hS]
  exact (paired (dualCover t) O b ν).zero_mem

end Reduced

include hr hn hc hn' hc' hv in
theorem pair_upper [IsNoetherian (Poly W) M] (ha : d.Algebraic) {r : ℕ}
    (hf : ∀ n < r, FibreData xs (d.layer (preserves d xs) n)) :
    ((table J).upper U c d r,(J.table ν).upper U c d r) ∈
      paired (dualCover t) (orbitRanks C xs) b ν := by
  rw [OrbitTable.upper,OrbitTable.upper]
  apply pair_sum
  intro n hn₀
  have : Module.Finite (Poly W) (power M (input D xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact pair_lift U c J hr hn hc hn' hc' hv (ha.layer (preserves d xs) n)
    (layer_killed M (input D xs) n) (hf n (Finset.mem_range.mp hn₀))

open BMSZ.Orbit.SYD

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem target_correction {w z : Signs} (a : Vacuum s t γ w z η ν) :
    Correction (dualCover t) ν := by
  by_cases h : γ = .C ∨ γ = .M
  · refine ⟨γ.cmExponent (intPair w),fun k ↦ ?_⟩
    change t.vacuum k⁻¹ * ν k = gradeDet C (t.rep k) 1 ^ _
    rw [← inv_inv (gradeDet C (t.rep k) 1 ^ _),← zpow_neg]
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc,← a.cm h k,← map_mul,inv_mul_cancel,map_one]
  refine ⟨0,fun k ↦ ?_⟩
  change t.vacuum k⁻¹ * ν k = _
  rw [(a.inactive_bd h k⁻¹).1,(a.inactive_bd h k).2,one_mul,zpow_zero]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem target_star_correction (a : StarVacuum s t) : Correction (dualCover t) 1 := by
  rcases D.d_cases with h|h
  · exact target_correction (a.dStar h)
  exact target_correction (a.cStar h)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
