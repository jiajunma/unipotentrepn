import CombUnipotent.Analysis.IntegralPolarCoordinates

/-! # The linearized source action and regularity on matrix coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit MvPolynomial
open scoped Classical TensorProduct

variable {V W G H M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P} {f : W →ₗ[ℂ] V}
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {u : G → M →+ M} {g : G} {k : H}

open Regular

namespace Compatible

def twist (d : Compatible s u) : G →* Module.End ℂ M where
  toFun g :=
    { toFun := fun m ↦ s.vacuum g • u g m
      map_add' := by intro m n; rw [map_add,smul_add]
      map_smul' := by intro c m; rw [d.linear,smul_comm,RingHom.id_apply] }
  map_one' := by
    ext m
    change s.vacuum 1 • u 1 m = m
    rw [map_one,d.one,one_smul]
  map_mul' := by
    intro g h
    ext m
    change s.vacuum (g*h) • u (g*h) m = s.vacuum g • u g (s.vacuum h • u h m)
    rw [d.linear,map_mul,d.mul,mul_smul]

variable (d : Compatible s u)

omit [IsScalarTower ℂ (Poly V) M] in
theorem twist_apply (g : G) (m : M) : d.twist g m = s.vacuum g • u g m := rfl

theorem twist_semi (g : G) (p : Poly V) (m : M) :
    d.twist g (p • m) = rename (conjugate (s.rep g⁻¹)) p • d.twist g m := by
  rw [twist_apply,d.semi,twist_apply,smul_comm]

/-- After the vacuum twist, the source action is algebraic in the underlying matrix.
Each vector has a finite polynomial expression. -/
def Algebraic (d : Compatible s u) : Prop :=
  ∀ m : M, ∃ F, Expression F ∧
    ∀ g, F (Infinitesimal.point (s.rep g).toLinearMap) = d.twist g m

variable {ι : Type*} {Z : Set (ι → ℂ)} {x : ι → ℂ} {l : (ι → ℂ) → G} {d : Compatible s u}

omit [IsScalarTower ℂ (Poly V) M] in
theorem Algebraic.local (h : d.Algebraic)
    (hl : Local Z x (fun y ↦ (s.rep (l y)).toLinearMap)) (m : M) :
    Local Z x (fun y ↦ d.twist (l y) m) := by
  obtain ⟨F,hF,he⟩ := h m
  have hc := Local.compose (fun y ↦ Infinitesimal.point (s.rep (l y)).toLinearMap)
    (Z := Z) (x := x) (fun i ↦ hl.post i) hF
  simpa only [he] using hc

omit [IsScalarTower ℂ (Poly V) M] in
theorem Algebraic.local_apply (h : d.Algebraic)
    (hl : Local Z x (fun y ↦ (s.rep (l y)).toLinearMap))
    {F : (ι → ℂ) → M} (hF : Expression F) :
    Local Z x (fun y ↦ d.twist (l y) (F y)) := by
  induction hF with
  | pure p m =>
    simp only [map_smul]
    exact Local.smul (Expression.local (Scalar.expression ⟨p,fun _ ↦ rfl⟩)) (h.local hl m)
  | add _ _ a b =>
    simp only [map_add]
    exact a.add b

end Compatible

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
