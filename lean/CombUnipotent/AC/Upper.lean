import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Analysis.IntegralPolarNoetherian
import CombUnipotent.AC.Full
import CombUnipotent.AC.Defect
import CombUnipotent.Analysis.IntegralCycleReflectionTable

/-! # The algebraic comparison in the full stabilizer group

Use the actual orbit representatives for the Cartan slice. On the matching
central summand the geometric expression is the sum over every source ideal
layer. The formula for the difference records which kernels are invisible
to the top cycle.
-/

noncomputable section

namespace BMSZ.AC

open Module Orbit Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open OrbitFibre.Regular
open scoped Fibres

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {F : Layers V X} (M : HC s X) (hF : Good F M.K)

/-- The source action cancels the vacuum character on the covering kernel. -/
def Matched (s : Cover G Q) (k : G → Module.End ℂ X) : Prop :=
  ∀ g, s.rep g = 1 → ∀ x, s.vacuum g • k g x = x

theorem HC.matched_graded (h : Matched s M.K) (g : G) (hg : s.rep g = 1) (z : F.Gr) :
    s.vacuum g • hF.graded g z = z := by
  induction z using BMSZ.AC.by_terms with
  | hz => simp
  | ha x y hx hy => rw [map_add,smul_add,hx,hy]
  | ht n x =>
    rw [M.move_class,← map_smul]
    exact congrArg (F.term n) (Subtype.ext (h g hg _))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (ha : ∀ u, F.act u = M.D (HC.direction Q u))

theorem HC.matched_algebraic (hs : Sheet s) (h : Matched s M.K) :
    (M.compatible hF ha).Algebraic := by
  let d := M.compatible hF ha
  rcases hs with ⟨p,hp⟩ | ⟨c,hrep,hv,_,_⟩
  · exact linear_regular d (M.regular hF) p hp
  intro m
  obtain ⟨A,B,hA,_,he⟩ := M.regular hF m
  refine ⟨_,hA,fun g ↦ ?_⟩
  let z := Infinitesimal.point (s.rep g).toLinearMap
  have h₁ : d.twist g m = A z + s.vacuum g • B z := he g
  have h₂ : d.twist g m = A z - s.vacuum g • B z := by
    calc
      _ = d.twist c (d.twist g m) := (M.matched_graded hF h c hrep _).symm
      _ = d.twist (c*g) m := by rw [map_mul]; rfl
      _ = _ := by
        have e := he (c*g)
        rw [map_mul s.rep,hrep,one_mul,map_mul s.vacuum,hv,neg_one_mul,neg_smul,neg_smul,
          ← sub_eq_add_neg] at e
        rw [d.twist_apply,map_mul s.vacuum,hv,neg_one_mul,neg_smul]
        exact e
  change A z = d.twist g m
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • A z = (2 : ℂ) • d.twist g m
  rw [two_smul,two_smul]
  nth_rw 1 [h₁]
  rw [h₂]
  abel

include ha hF in
theorem HC.noetherian : IsNoetherian (Poly V) F.Gr := by
  have := hF.fg
  obtain ⟨n,a,h⟩ := finite_selection (HC.direction Q)
  apply noetherian_of_expansions a
  intro u
  obtain ⟨r,hr⟩ := h u
  have he : F.act u = ∑ j, r j • F.act (a j) := by
    simp only [ha,← map_smul,← map_sum,hr]
  refine ⟨r,fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  have hz : F.shift u z = ∑ j, r j • F.shift (a j) z := by
    apply Subtype.ext
    funext k
    cases k with
    | zero => simp [Layers.shift]
    | succ k =>
      simp only [Layers.shift,LinearMap.coe_mk,AddHom.coe_mk,Layers.move,
        Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,he,
        LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [Layers.X_smul,Layers.symbol_mk,hz,map_sum,map_smul]

omit [FiniteDimensional ℂ W] in
theorem covers_id (t : Cover H P) : Covers t id :=
  fun g hg ↦ t.onto g ⟨hg.1.1,hg.2⟩

/-- The full cycle, using complex group actions directly. -/
abbrev classes (t : Cover H P) (xs : DualPart) :=
  (Stabilizer.associated.{0} ((orbitRanks_placed P xs).index t) (covers_id t)).via id

abbrev table (t : Cover H P) (xs : DualPart) :=
  Stabilizer.table.{0} ((orbitRanks_placed P xs).index (dualCover t))

theorem table_formula (t : Cover H P) (xs : DualPart) :
    (table t xs).Formula (classes (dualCover t) xs) :=
  Stabilizer.formula _ (covers_id _)

namespace Model
variable [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {xs : DualPart} {m : ℕ} (Z : Model s t α β b)

/-- Theorem 8.17 on the matching summand, in the polynomial model. The right
side uses the stabilizers of all open orbits and every source ideal layer. -/
theorem theorem_8_17 (c : Polarized P Q xs α β) (hs : Sheet s) (h : Matched s M.K)
    (hm : power F.Gr (input Q xs) m = ⊥) :
    let B := (Z.presentation M ha).raising Z.onto Z.tgt
    let E := classes (dualCover t) xs
    ∃ hT : Good B.layers (Z.K M),
      (∃ n, power B.layers.Gr (output P xs) n = ⊥) ∧
      E.valid hT.graded ∧
      E.value hT.graded ≤ (table t xs).upper Z.actions c (M.compatible hF ha) m := by
  have := M.noetherian hF ha
  obtain ⟨hT,hf,he,_⟩ := Z.lift_good M hs hF ha
  exact ⟨hT,(quotient_upper Z.actions c (M.matched_algebraic hF ha hs h)
    (table_formula t xs) hm _ hf he).2⟩

end Model
end BMSZ.AC
