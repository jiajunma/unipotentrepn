import CombUnipotent.Analysis.IntegralPolarSeparation

/-! # Regular coefficients on the source and local representatives of induced sections -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit MvPolynomial
open scoped Classical TensorProduct

variable {V W G H M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P} {f : W →ₗ[ℂ] V}
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {v : G → M →+ M} {g : G} {k : H}

open Regular


def matrixPolynomials (s : Cover G Q) : Set (G → ℂ) :=
  {f | ∃ p : Poly V, ∀ g, eval (Infinitesimal.point (s.rep g).toLinearMap) p = f g}

theorem matrixConstants (s : Cover G Q) (c : ℂ) : (fun _ ↦ c) ∈ matrixPolynomials s :=
  ⟨C c,fun _ ↦ eval_C _⟩

variable {ι : Type*} {Z : Set (ι → ℂ)} {x : ι → ℂ} {l : (ι → ℂ) → G}
  {d : Compatible s v} {Y : Module.End ℂ V}

omit [IsScalarTower ℂ (Poly V) M] [Module (Poly V) M] in
theorem sum_local {κ : Type*} (u : Finset κ) {F : κ → (ι → ℂ) → M}
    (hf : ∀ i, Local Z x (F i)) : Local Z x (fun z ↦ ∑ i ∈ u, F i z) := by
  induction u using Finset.induction_on with
  | empty => simpa using (Expression.constant (ι := ι) (0:M)).local (Z := Z) (x := x)
  | insert i u hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

theorem local_lift [FiniteDimensional ℂ V] [FiniteDimensional ℂ (Fibre M Y)] (ha : d.Algebraic)
    (hl : Local Z x (fun y ↦ (s.rep (l y)).toLinearMap))
    {U : G → Fibre M Y}
    (hu : ∀ e : Dual ℂ (Fibre M Y), (fun g ↦ e (U g)) ∈ matrixPolynomials s) :
    ∃ j : G → M, (∀ g, (multiple M (point Y).asIdeal).mkQ (j g) = U g) ∧
      Local Z x (fun y ↦ d.twist (l y) (j (l y)⁻¹)) := by
  let e := Module.finBasis ℂ (Fibre M Y)
  choose u he using fun i ↦ (multiple M (point Y).asIdeal).mkQ_surjective (e i)
  refine ⟨fun g ↦ ∑ i, e.coord i (U g) • u i,?_,?_⟩
  · intro g
    simp only [map_sum,LinearMap.map_smul_of_tower,he,Basis.coord_apply,e.sum_repr]
  simp only [map_sum,map_smul]
  apply sum_local
  intro i
  obtain ⟨p,hp⟩ := hu (e.coord i)
  have h := Local.polynomial (fun y ↦ Infinitesimal.point (s.rep (l y)⁻¹).toLinearMap)
    (Z := Z) (x := x) (fun i ↦ hl.inverse.post i) p
  simp only [hp] at h
  exact h.smul (ha.local hl _)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
