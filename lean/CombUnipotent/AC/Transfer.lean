import CombUnipotent.AC.Regular

/-! # The map on the entire Grothendieck group in JAMS §§4 and 8

A generator may be any regular representation of one full source stabilizer.
At each target representative we require the same quotient class for every
joint point over those two representatives. In the absence of such a point
the summand vanishes. The formula uses both vacuum factors.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Fibres

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

abbrev KGroup (s : Cover G Q) (ys : DualPart) :=
  (Stabilizer.full s (orbitRanks Q ys)).K

abbrev Generator (s : Cover G Q) (ys : DualPart) :=
  Stabilizer.Entry (Stabilizer.groupAt s (orbitRanks Q ys)) (Stabilizer.coordinates s)

def incident (P : ClassicalSpace W) (Q : ClassicalSpace V)
    (i : (orbitRanks Q ys).points) (j : (orbitRanks P xs).points) :=
  {f : W →ₗ[ℂ] V | f ∈ P.polarization Q ∧
    P.momentLeft Q f = (orbitRanks P xs).matrix j ∧
    P.momentRight Q f = (orbitRanks Q ys).matrix i}

/-- Coinvariants by the kernel of the projection to the target stabilizer. -/
def relations (A : Generator s ys) (f : W →ₗ[ℂ] V) : Submodule ℂ A.space :=
  Submodule.span ℂ {x | ∃ g : Stabilizer.groupAt s (orbitRanks Q ys) A.base,
    g.val ∈ s.stabilizer f ∧ ∃ y, s.vacuum g.val • A.action g y - y = x}

/-- The equations are imposed for every partner, including lifts through the
cover. The quotient representation itself must be regular. -/
def Summand (A : Generator s ys) (t : Cover H P) (j : (orbitRanks P xs).points)
    (v : KGroup (dualCover t) xs) : Prop :=
  let Z := incident P Q A.base j
  (¬ Z.Nonempty → v = 0) ∧
  ∀ f ∈ Z, ∃ B : Generator (dualCover t) xs, ∃ h : B.base = j,
    v = (Stabilizer.full (dualCover t) (orbitRanks P xs)).bundle B ∧
    ∃ q : A.space →ₗ[ℂ] B.space, Function.Surjective q ∧ q.ker = relations A f ∧
      ∀ (k : Stabilizer.groupAt (dualCover t) (orbitRanks P xs) j)
        (g : Stabilizer.groupAt s (orbitRanks Q ys) A.base), s.Matches t f g.val k.val →
          ∀ x, B.atBase h k (q x) = (t.vacuum k.val * s.vacuum g.val) • q (A.action g x)

def OnGenerators (L : KGroup s ys →+ KGroup (dualCover t) xs) : Prop :=
  ∀ A : Generator s ys, ∃ v : (orbitRanks P xs).points → KGroup (dualCover t) xs,
    (∀ j, Summand A t j (v j)) ∧
    L ((Stabilizer.full s (orbitRanks Q ys)).bundle A) = ∑ j, v j

section Fibre
variable [AddCommGroup X] [Module (Poly V) X] [Module ℂ X] [IsScalarTower ℂ (Poly V) X]
    {u : G → X →+ X} (d : Compatible s u)

/-- A source value that keeps both central characters. Its polynomiality is
proved on the full group of the cover before taking any geometric quotient. -/
def reducedClass (ys : DualPart) : KGroup s ys :=
  ∑ i : (orbitRanks Q ys).points,
    Stabilizer.read _ (Stabilizer.coordinates s) i (fun g x ↦ Stabilizer.representation d i g x)

theorem regular_fibre (hr : Rational s (compactOp d)) (i : (orbitRanks Q ys).points) :
    Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys)) (Stabilizer.coordinates s)
      (Stabilizer.representation d i) := by
  intro z
  let U := multiple X (point ((orbitRanks Q ys).matrix i)).asIdeal
  obtain ⟨x,rfl⟩ := U.mkQ_surjective z
  obtain ⟨A,B,hA,hB,he⟩ := hr x
  let e := Sum.inl (α := Coordinate V) (β := Bool)
  have h₁ := (Stabilizer.pull e hA).post (U.mkQ.restrictScalars ℂ)
  have h₂ := (Stabilizer.pull e hB).post (U.mkQ.restrictScalars ℂ)
  refine ⟨_,Regular.Expression.smul (Regular.Scalar.coord (Sum.inr false))
    (h₁.add (Regular.Expression.smul (Regular.Scalar.coord (Sum.inr true)) h₂)),fun g ↦ ?_⟩
  let w := Infinitesimal.point (s.rep g.val).toLinearMap
  change s.vacuum g.val⁻¹ • (U.mkQ (A w) + s.vacuum g.val • U.mkQ (B w)) = U.mkQ (u g.val x)
  rw [← LinearMap.map_smul_of_tower,← map_add,← he g.val,LinearMap.map_smul_of_tower,
    ← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  rfl

def allLayers (xs : DualPart) (m : ℕ) : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) :=
  ∑ n ∈ Finset.range m, reducedClass (d.layer (preserves d xs) n)
    (DualPart.momentDescent xs (finrank ℂ V))

end Fibre

variable [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

/-- Agreement on every reduced module. It includes source fibres carrying both
central characters. The incidence formula specifies the same homomorphism on
generators without imposing a global extension of the stabilizer action. -/
def ReducedFormula (c : Polarized P Q xs α β)
    (L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module (Poly V) X] [Module ℂ X] [IsScalarTower ℂ (Poly V) X]
    [Module.Finite (Poly V) X] {u : G → X →+ X} (d : Compatible s u),
    Rational s (compactOp d) → input Q xs ≤ Module.annihilator (Poly V) X →
      L (reducedClass d (DualPart.momentDescent xs (finrank ℂ V))) = (table t xs).lift Z.actions c d

/-- Issue 56. The full positive homomorphism and the representation formula. -/
def GeometricMap (xs : DualPart) : Prop :=
  ClassicalCover s → ClassicalCover t →
  Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  ∀ h : DualPart.RegularDescent xs (finrank ℂ V), ∀ hx : (shape P xs).Nonempty,
    ∃ L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs,
      Monotone L ∧ OnGenerators L ∧ ReducedFormula Z (Z.polar h hx) L ∧
      ∀ (X : Type) [AddCommGroup X] [Module (Poly V) X] [Module ℂ X]
        [IsScalarTower ℂ (Poly V) X] [IsNoetherian (Poly V) X]
        {u : G → X →+ X} (d : Compatible s u), Rational s (compactOp d) →
        ∀ m, power X (input Q xs) m = ⊥ →
          L (allLayers d xs m) = (table t xs).upper Z.actions (Z.polar h hx) d m

section Layers
variable [AddCommGroup X] [Module (Poly V) X] [Module ℂ X] [IsScalarTower ℂ (Poly V) X]
  {u : G → X →+ X} {d : Compatible s u} {I : Ideal (Poly V)} {S : Submodule (Poly V) X}

omit [FiniteDimensional ℂ V] in
theorem rational_sub (hr : Rational s (compactOp d)) (hs : Stable u S) :
    Rational s (compactOp (d.subspace hs)) := by
  let U := S.restrictScalars ℂ
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  intro x
  obtain ⟨A,B,hA,hB,he⟩ := hr x.val
  refine ⟨_,_,hA.post p,hB.post p,fun g ↦ ?_⟩
  have e : p (u g x.val) = hs.restrict g x := DFunLike.congr_fun hp (hs.restrict g x)
  change s.vacuum g • hs.restrict g x = p _ + s.vacuum g • p _
  have h := congrArg p (he g)
  rw [map_smul,map_add,map_smul] at h
  exact (congrArg (s.vacuum g • ·) e.symm).trans h

omit [FiniteDimensional ℂ V] in
theorem rational_quotient (hr : Rational s (compactOp d)) (hs : Stable u S) :
    Rational s (compactOp (d.quotient hs)) := by
  intro y
  obtain ⟨x,rfl⟩ := S.mkQ_surjective y
  obtain ⟨A,B,hA,hB,he⟩ := hr x
  let p := S.mkQ.restrictScalars ℂ
  refine ⟨_,_,hA.post p,hB.post p,fun g ↦ ?_⟩
  change s.vacuum g • p (compactOp d g x) = p _ + s.vacuum g • p _
  have h := congrArg p (he g)
  rwa [map_smul,map_add,map_smul] at h

omit [FiniteDimensional ℂ V] in
theorem rational_layer (hr : Rational s (compactOp d)) (h : Preserves u I) (n : ℕ) :
    Rational s (compactOp (d.layer h n)) :=
  rational_quotient (rational_sub hr (h.powers n)) (h.multiple_stable n)

theorem reducedClass_eq [Module.Finite (Poly V) X] (ha : d.Algebraic)
    (hv : (classes s ys).valid u) (hi : output Q ys ≤ Module.annihilator (Poly V) X) :
    reducedClass d ys = (classes s ys).value u := by
  let J := (orbitRanks_placed Q ys).index s
  refine Eq.trans ?_ ((Stabilizer.reduced J).thin (covers_id s) ha hv hi).symm
  apply Finset.sum_congr rfl
  intro i _
  have := finite_fibre X ((orbitRanks Q ys).matrix i)
  rw [Stabilizer.term_eq ha]
  exact Stabilizer.read_action (Stabilizer.regular ha i)

variable [IsNoetherian (Poly V) X] {m : ℕ}

theorem allLayers_eq (ha : d.Algebraic) (hm : power X (input Q xs) m = ⊥) :
    allLayers d xs m = (classes s (DualPart.momentDescent xs (finrank ℂ V))).value u := by
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  have hv : (classes s ys).valid u :=
    valid_iff.mpr ⟨inferInstance,⟨m,hm⟩,_,rfl,d,ha⟩
  rw [Associated.powers hv (preserves d xs) m hm]
  apply Finset.sum_congr rfl
  intro i _
  have : Module.Finite (Poly V) (power X (input Q xs) i) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact reducedClass_eq (ha.layer _ _) (Associated.valid_layer hv (preserves d xs) i)
    (layer_killed _ _ _)

variable {Z} {c : Polarized P Q xs α β}
    {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
    [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)] in
theorem ReducedFormula.layers (h : ReducedFormula Z c L) (hr : Rational s (compactOp d))
    (m : ℕ) : L (allLayers d xs m) = (table t xs).upper Z.actions c d m := by
  rw [allLayers,OrbitTable.upper,map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have : Module.Finite (Poly V) (power X (input Q xs) i) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact h _ (d.layer (preserves d xs) i) (rational_layer hr _ _) (layer_killed _ _ _)

end Layers

/-- Any map satisfying the reduced formula gives the intrinsic upper bound
on the matching block, without a separate hypothesis on thickenings. -/
theorem Model.upper_via {c : Polarized P Q xs α β}
    {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
    (hL : ReducedFormula Z c L) (hs : Sheet s)
    [AddCommGroup X] [Module ℂ X] (M : HC s X) (hk : Matched s M.K)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {m : ℕ} (hm : power F.Gr (input Q xs) m = ⊥) :
    let B := (Z.presentation M ha).raising Z.onto Z.tgt
    let E := classes (dualCover t) xs
    ∃ hT : Good B.layers (Z.K M), E.valid hT.graded ∧
      E.value hT.graded ≤ L ((classes s (DualPart.momentDescent xs (finrank ℂ V))).value hF.graded) := by
  have := M.noetherian hF ha
  obtain ⟨hT,_,hv,h⟩ := Model.theorem_8_17 M hF ha Z c hs hk hm
  have hr : Rational s (compactOp (M.compatible hF ha)) := M.regular hF
  rw [← hL.layers hr m,allLayers_eq (M.matched_algebraic hF ha hs hk) hm] at h
  exact ⟨hT,hv,h⟩

end BMSZ.AC
