import CombUnipotent.Analysis.SphericalRootsBackward

/-! # A square local submersion with the compact-center equation included -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Adapted
open RootDensity Real Polar Polar.Tangent Topology Filter

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T} {J : Subgroup G}

abbrev Domain (R : Signature) (m n : ℕ) :=
  (Coord n × Coord R.rank) × (Coord n × Angular R m)

abbrev Range (R : Signature) (m n : ℕ) := Space R m × Coord n × Coord n

variable (P : Adapted V J) (U : RootPath V o) (u : G)

def cycle : Probe T (Domain R m n) :=
  let a := ContinuousLinearMap.fst ℝ (Coord n × Coord R.rank) (Coord n × Angular R m)
  let b := ContinuousLinearMap.snd ℝ (Coord n × Coord R.rank) (Coord n × Angular R m)
  let p := U.path.param ((ContinuousLinearMap.fst ℝ _ _).comp a)
  let q := P.line.param ((ContinuousLinearMap.snd ℝ _ _).comp a)
  let r := (U.path.conj (V.proj u)).param ((ContinuousLinearMap.fst ℝ _ _).comp b)
  let s := P.angular.param ((ContinuousLinearMap.snd ℝ _ _).comp b)
  ((p.mul q).mul r).mul s

omit [IsTopologicalGroup G] in
theorem cycle_val (x : Domain R m n) :
    (P.cycle U u).f x = V.proj (U.u x.1.1) * V.proj (A.a x.1.2) *
      (V.proj u * V.proj (U.u x.2.1) * (V.proj u)⁻¹) * P.angular.f x.2.2 := rfl

omit [IsTopologicalGroup G] in
theorem cycle_add (x : Domain R m n) :
    (P.cycle U u).tangent x = U.path.tangent x.1.1 + Polar.Tangent.axis R m x.1.2 +
        (U.path.conj (V.proj u)).tangent x.2.1 + right R m x.2.2 := by
  simp only [cycle,Probe.tangent_mul,Probe.tangent_param,P.angular_tangent,P.line_tangent]
  rfl

def compactPath (n : ℕ) : Probe T (Domain R m n) :=
  P.angular.param ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def select (m : ℕ) (o : Order R n) : Space R m →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (.inl (.inl (.inr (o i))))

def spare (m : ℕ) (o : Order R n) : Domain R m n →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (.inl (.inl (o i)))).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def total (x : Domain R m n) : Range R m n :=
  (Probe.chart T ((P.cycle U u).f x), select m o (Probe.chart T ((P.compactPath n).f x)),spare m o x)

def derivative : Domain R m n →L[ℝ] Range R m n :=
  (P.cycle U u).tangent.prod (((select m o).comp (P.compactPath n).tangent).prod (spare m o))

omit [IsTopologicalGroup G] in
theorem differential : HasStrictFDerivAt (P.total U u) (P.derivative U u) 0 :=
  (P.cycle U u).chart_derivative.prodMk
    (((select m o).comp_hasStrictFDerivAt (P.compactPath n).chart_derivative).prodMk
      (spare m o).hasStrictFDerivAt)

variable {u}
  (hu : ∀ s : ℝ, A.a (s • height R) * u = u * A.a (-(s • height R)))

include hu in
theorem kernel {x : Domain R m n} (he : P.derivative U u x = 0) : x = 0 := by
  have h : (P.cycle U u).tangent x = 0 := congrArg Prod.fst he
  rw [P.cycle_add] at h
  have hs : select m o (P.angular.tangent x.2.2) = 0 := congrArg (fun z ↦ z.2.1) he
  rw [P.angular_tangent] at hs
  have hc : x.2.2 = 0 := by
    ext i
    rcases i with (i|i)|i
    · obtain ⟨j,rfl⟩ := o.surjective i
      have hv : spare m o x = 0 := congrArg (fun z ↦ z.2.2) he
      exact congrFun hv j
    · obtain ⟨j,rfl⟩ := o.surjective i
      exact congrFun hs j
    · have hh := congrFun h (.inl (.inr i))
      simpa [U.no_center,U.backward_center hu,right,Polar.Tangent.axis] using hh
  rw [hc,map_zero,add_zero] at h
  have ha : x.1.2 = 0 := by
    ext i
    have hh := congrFun h (.inr i)
    simpa [U.no_radial,U.backward_radial hu,Polar.Tangent.axis] using hh
  rw [ha,map_zero,add_zero] at h
  have hx : x.1.1 = 0 := by
    apply U.basis.injective
    ext i
    have hh := congrFun h (.inl (.inl (.inr (o i))))
    rw [Pi.add_apply,U.backward_zero hu,add_zero] at hh
    rw [map_zero,← U.frame]
    exact hh
  rw [hx,map_zero,zero_add] at h
  have hy : x.2.1 = 0 := (U.path.conjugate_inj (V.proj u) U.injective)
    (h.trans (map_zero _).symm)
  exact Prod.ext (Prod.ext hx ha) (Prod.ext hy hc)

theorem dimensions (o : Order R n) (m : ℕ) :
    Module.finrank ℝ (Domain R m n) = Module.finrank ℝ (Range R m n) := by
  have he : Fintype.card R.Positive = n := by rw [← Fintype.card_congr o,Fintype.card_fin]
  simp only [Domain,Range,Space,Angular,Coord,Axes,Angles,Module.finrank_prod,
    Module.finrank_pi,Fintype.card_sum,Fintype.card_fin,he]
  omega

include hu in
theorem open_at : Filter.map (P.total U u) (𝓝 0) = 𝓝 0 := by
  have hi : Function.Injective (P.derivative U u) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun _ he ↦ P.kernel U hu he
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (P.derivative U u).toLinearMap) (dimensions o m)).mp hi
  have hz : P.total U u 0 = 0 := by
    simp only [total,Probe.zero,Probe.chart,T.chart_one,smul_zero,map_zero,Prod.mk_zero_zero]
  rw [(P.differential U u).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs),hz]

end BMSZ.Analysis.Positive.ClassicalRoots.Adapted
