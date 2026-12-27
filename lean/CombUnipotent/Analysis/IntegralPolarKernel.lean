import CombUnipotent.Analysis.IntegralPolarTwist

/-! # Local vanishing of the transported source-ideal relations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

universe u g w
variable {G : Type g} {H : Type*} [Group G] [Group H] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}


variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}

variable {s : Cover G Q} {t : Cover H P} {x : Module.End ℂ W} {z : ι → ℂ}
  {g : G} {k : H} {c : Polarized P Q xs α β}

variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {v : G → M →+ M}

open Regular
variable {d : Compatible s v} {l : (ι → ℂ) → G}

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
omit [FiniteDimensional ℂ V] in
theorem carry (c : Polarized P Q xs α β) {w : ι → ℂ}
    (he : howeAction (1,s.rep g) (β z) = β w) :
    (s.rep g⁻¹).conj ((β w).comp (α w)) = P.momentRight Q (β z) := by
  rw [c.adj,← ClassicalSpace.momentRight,← he,
    P.momentRight_howeAction Q P.isometryGroup.one_mem (s.compact g).1,map_inv]
  exact (s.rep g).conj.symm_apply_apply _

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
omit [FiniteDimensional ℂ V] [Module ℂ M] [IsScalarTower ℂ (Poly V) M] in
theorem symbol_congr (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    {p q : Poly V} (hp : ∀ Y, ev Y p = ev Y q) (m : M) : p • m = q • m := by
  apply sub_eq_zero.mp
  rw [← sub_smul]
  exact Module.mem_annihilator.mp (hi (show p-q ∈ input Q xs from
    fun Y _ _ ↦ by rw [map_sub,hp,sub_self])) m

theorem local_kernel (c : Polarized P Q xs α β) (ha : d.Algebraic)
    (hi : input Q xs ≤ Module.annihilator (Poly V) M) {w : ι → ℂ}
    (hl : Local (points P Q xs β x) w (fun y ↦ (s.rep (l y)).toLinearMap))
    (he : ∀ y ∈ points P Q xs β x, howeAction (1,s.rep (l y)) (β z) = β y)
    (m : M) (hm : m ∈ multiple M (point (P.momentRight Q (β z))).asIdeal) :
    Relation (purePair (Poly V) M x) (points P Q xs β x) w (fun y ↦ d.twist (l y) m) := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro p hp m _
    obtain ⟨F,hF,hp'⟩ := hl.changePolynomial p
    have hh (y) (hy : y ∈ points P Q xs β x) :
        ev ((β y).comp (α y)) (F y) = 0 := by
      rw [hp',c.carry (he y hy)]
      exact RingHom.mem_ker.mp hp
    apply (transfer_local c.source_map hF (ha.local hl m) hh).congr
    intro y _
    rw [d.twist_semi]
    exact symbol_congr hi (fun Y ↦ by rw [conjugate_eval,hp']) _
  intro r q hr hq
  simp only [map_add]
  exact Relation.add purePair_balanced hr hq

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
