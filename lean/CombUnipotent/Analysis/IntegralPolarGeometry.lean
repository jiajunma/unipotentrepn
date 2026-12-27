import CombUnipotent.Analysis.IntegralPolarPull

/-! # Pointwise pullbacks and the two stabilizers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

universe u g w
variable {G H : Type*} [Group G] [Group H] {V W : Type*} [AddCommGroup V] [Module ℂ V]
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

omit [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem polarized (c : Polarized P Q xs α β) (z : ι → ℂ) : β z ∈ P.polarization Q := by
  rw [← c.onto]
  exact LinearMap.mem_range_self _ _

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem partner_exists (c : Polarized P Q xs α β)
    (s : Cover G Q) (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    (hk : (t.rep k).conj x = x) :
    ∃ g, s.Matches t (β z) g k := by
  have he : P.momentLeft Q (β z) = x := hz.1
  apply s.exists_match t c.dual (c.polarized z) c.regular (he.symm ▸ hx)
    (fun n ↦ (hz.2 n).le)
  rwa [he]

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem one_orbit (c : Polarized P Q xs α β) (s : Cover G Q)
    (hx : HasColumns x xs) (hz : z ∈ points P Q xs β x)
    {w : ι → ℂ} (hw : w ∈ points P Q xs β x) :
    ∃ g, howeAction (1,s.rep g) (β z) = β w := by
  have he : P.momentLeft Q (β z) = x := hz.1
  obtain ⟨i,hi,hh⟩ := regular_transitive c.dual (c.polarized z) (c.polarized w) c.regular
    (he.symm ▸ hx) (fun n ↦ (hz.2 n).le) (fun n ↦ (hw.2 n).le) (he.trans hw.1.symm)
  obtain ⟨g,rfl⟩ := s.onto i hi
  exact ⟨g,LinearMap.ext hh⟩

namespace PolynomialActions

omit [FiniteDimensional ℂ V] in
omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem pointwise (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (h : s.Matches t (β z) g k) (p : MvPolynomial ι ℂ) :
    eval z (b.move k (a g p)) = (t.vacuum k * s.vacuum g) * eval z p := by
  obtain ⟨r,hr,he⟩ := m.target k
  obtain ⟨q,hq,hf⟩ := m.source g
  have hi : q (r z) = z := by
    apply LinearMap.ker_eq_bot.mp c.injective
    rw [hq,hr]
    exact h.inverse.fixed
  rw [he,hf,hi,mul_assoc]

omit [FiniteDimensional ℂ V] in
omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem fixed (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (h : ∀ v, s.rep g (β z v) = β z v) (p : MvPolynomial ι ℂ) :
    eval z (a g p) = s.vacuum g * eval z p := by
  obtain ⟨q,hq,hf⟩ := m.source g
  rw [hf]
  have hi : q z = z := by
    apply LinearMap.ker_eq_bot.mp c.injective
    rw [hq]
    have he := (s.stabilizer_matches t (f := β z) ⟨g,h⟩).inverse.fixed
    rwa [inv_one,map_one] at he
  rw [hi]

omit [FiniteDimensional ℂ V] in
omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem fixes (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    {K : Type*} {i : K → H} (hi : ∀ j, (t.rep (i j)).conj x = x) : Fixes b i x := by
  intro j p hp
  let e := t.rep (i j)⁻¹
  have he : e.conj x = x := by
    rw [show e = (t.rep (i j)).symm from map_inv _ _]
    exact (t.rep (i j)).conj.symm_apply_eq.mpr (hi j).symm
  refine ⟨rename (conjugate e) p,RingHom.mem_ker.mpr ?_,?_⟩
  · rw [conjugate_eval,he]
    exact RingHom.mem_ker.mp hp
  intro v
  obtain ⟨r,hr,hv⟩ := m.target (i j)
  apply MvPolynomial.funext
  intro w
  have hh := P.momentLeft_howeAction Q (t.compact (i j)⁻¹).1 Q.isometryGroup.one_mem (β w)
  have hx : (α (r w)).comp (β (r w)) = e.conj ((α w).comp (β w)) := by
    rw [c.adj,c.adj,hr]; exact hh
  rw [Algebra.smul_def,Algebra.smul_def,c.target_map,hv,map_mul,map_mul,hv]
  have ht := pullback_eval β α p (r w)
  have hp' := pullback_eval β α (rename (conjugate e) p) w
  rw [aeval_eq_eval,hx] at ht
  rw [aeval_eq_eval,conjugate_eval] at hp'
  rw [ht,hp',mul_left_comm]

end PolynomialActions

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
