import CombUnipotent.Analysis.IntegralPolarOutput

/-! # Algebraicity and finite generation of the target and stability of the source ideal -/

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

omit [IsScalarTower ℂ (Poly V) M] in
theorem preserves (d : Compatible s v) (xs : DualPart) :
    Preserves v (input Q xs) := by
  intro g p hp
  exact ⟨_,rankIdeal_stable (s.rep g⁻¹) (fun _ h ↦ Q.conj_mem_p (s.compact _) h) p hp,
    d.semi g p⟩

namespace PolynomialActions

open TensorProduct

variable (m : PolynomialActions s t β a b)

include m c in
omit [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem target_matrix (p : MvPolynomial ι ℂ) :
    MatrixMap (dualCover t) (fun k ↦ t.vacuum k⁻¹ • b.move k p) := by
  choose q hq hh using m.target
  have hp (k : H) : t.vacuum k⁻¹ • b.move k p = aeval (Fock.variablePull (q k)) p := by
    rw [Fock.pull_formula (hh k),C_mul',← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  obtain ⟨l,hl⟩ := β.exists_leftInverse_of_injective c.injective
  have he (z : ι → ℂ) : MatrixMap (dualCover t) (fun k ↦ q k z) := by
    let R : Module.End ℂ W →ₗ[ℂ] (ι → ℂ) := l.comp (LinearMap.llcomp ℂ W W V (β z))
    have h (k) : R ((dualCover t).rep k).toLinearMap = q k z := by
      have hh : (β z).comp (t.rep k).toLinearMap = β (q k z) := by
        rw [hq,map_inv]; rfl
      change l ((β z).comp (t.rep k).toLinearMap) = _
      rw [hh]; exact DFunLike.congr_fun hl _
    simpa only [h] using (MatrixMap.matrix (dualCover t)).post R
  have hv (i : ι) : MatrixMap (dualCover t) (fun k ↦ Fock.variablePull (q k) i) := by
    simp only [Fock.variablePull,mul_comm (X _),C_mul']
    apply MatrixMap.sum
    exact fun _ ↦ ((he _).post (LinearMap.proj i)).smul (MatrixMap.constant _)
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact MatrixMap.constant _
  | add _ _ hi hj => simp only [map_add]; exact hi.add hj
  | mul_X _ i hi =>
    simp only [map_mul,aeval_X]
    exact MatrixMap.pair (LinearMap.mul ℂ _) hi (hv i)

include m c in
omit [FiniteDimensional ℂ V] [Module ℂ M] [IsScalarTower ℂ (Poly V) M] in
theorem target_algebraic (v : G → M →+ M) :
    (m.target_compatible (c := c) v).Algebraic := by
  intro w
  change MatrixMap (dualCover t) (fun k ↦ t.vacuum k⁻¹ • b.action v k w)
  obtain ⟨r,rfl⟩ := (diagonal (Poly V) (Poly W) a v).mkQ_surjective w
  induction r using TensorProduct.inductionOn with
  | add _ _ hi hj => simp only [map_add,smul_add]; exact hi.add hj
  | tmul p y =>
    let L := ((diagonal (Poly V) (Poly W) a v).mkQ.restrictScalars ℂ).comp
      (((TensorProduct.mk (Poly V) (MvPolynomial ι ℂ) M).flip y).restrictScalars ℂ)
    have he (k) : L (t.vacuum k⁻¹ • b.move k p) =
        t.vacuum k⁻¹ • b.action v k ((diagonal (Poly V) (Poly W) a v).mkQ (p ⊗ₜ[Poly V] y)) := by
      rw [map_smul]; rfl
    simpa only [he] using (m.target_matrix (c := c) p).post L

include m c in
theorem target_finite [Module.Finite (Poly V) M] (ha : d.Algebraic) :
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a v) :=
  m.lemma_8_3 d ha ⟨c.dual,c.polarized,LinearMap.ker_eq_bot.mp c.injective,c.adj⟩
    c.source_map c.target_map

end PolynomialActions

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
