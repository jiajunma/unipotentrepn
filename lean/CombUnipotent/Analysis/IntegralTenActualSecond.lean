import CombUnipotent.Analysis.IntegralTenActualClasses

/-! # The second lift as a class of stabilizer representations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {xs : DualPart} {s : Kind} {q p : Signs}
  {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {γ : UnitaryCharacter A.G} {w : MarkedCycle}
  {μ : ℝ} {J : Pairing X Y}
  (a : d.Phases) (Z : d.Integrals γ π J μ)

section
variable (b : S.CoverData) {r : A.G →* (X →L[ℂ] X)}
  {Ω : Oscillator (S.G × A.G) l} {E : Pairing X Y}
  {P₁ : Seminorm ℂ (CompletedTensor X (Model l))}
  {P₂ : Seminorm ℂ (CompletedTensor Y (Model l))} {c : ℝ}
  {Q : A.G → Pairing X Y}
  (I : MatrixIntegral A.dg Q (fun g ↦ Ω.coeff (1,g)) P₁ P₂ c)

theorem Bound.evaluations (hd : A.sig.kind = S.sig.kind.dual)
    (hQ : ∀ g x u, Q g x u = E (r g x) u) (h : Bound b xs Ω r w)
    (hp : (assignment b xs).has ((Symplectic.target Ω).onQuotient I) w) :
    Realized b xs ((Symplectic.target Ω).onQuotient I) w := by
  have e : Q = Symplectic.coefficients r E :=
    funext fun g ↦ LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ hQ g x u
  subst Q
  exact realized b ⟨hp,Bound.input b hd I (interpreted _ _) h hp⟩
end

abbrev intermediate :=
  (Symplectic.target d.first).onQuotient (Z.I.source.step 1)

/-- Reapply the polar bound to the actual first integral quotient.
Only its class on the middle orbit is needed. -/
theorem second_dominated (h : Setup s xs q) (hk : S.sig.kind = s)
    (hS : (S.sig.p,S.sig.q) = p) (he : p.1 + p.2 = xs.sum)
    (hU : (U.sig.p,U.sig.q) = finalSig s xs q)
    (hI : onOrbit a.middle xs (intermediate d Z) w) :
    Bound a.target (doubledOrbit s xs (q.1+q.2)) d.second
      (intermediate d Z) (secondMap s xs q p w) := by
  have hM := (dimension S hS).trans he
  have hT : S.sig.kind = U.sig.kind.dual := by rw [d.tgt,dual_dual]
  have hY := d.tgt.trans (congrArg Kind.dual hk)
  have hdrop (i : ℕ) :
      (xs.drop i).sum =
        ((DualPart.momentDescent (doubledOrbit s xs (q.1+q.2)) (finrank ℂ S.V)).drop i).sum := by
    rw [hM,h.good.doubled_descent h.part]
    exact padded xs i
  have hF := reindex hdrop a.middle hI
  have hf := (h.good.doubled_good h.part).1
  rw [← hM] at hf
  have hd := (h.good.induced h.part h.size).valid
  rw [← hY] at hd
  have b' := bound a.target a.middle hT d.D'
    (a.second.normalized a.target.standard a.middle.standard (.inl hT)) hd hf
    (doubled_dimension h hU) (quotient_domain d.first (Z.I.source.step 1)) hF
  rw [hY,hS,hU] at b'
  exact b'

/-- The second cycle theory is defined on the full bounded category.
The line assertion at the individual quotient follows from the bound. -/
theorem second_classes (h : Setup s xs q) (hk : S.sig.kind = s)
    (hS : (S.sig.p,S.sig.q) = p) (he : p.1 + p.2 = xs.sum)
    (hU : (U.sig.p,U.sig.q) = finalSig s xs q)
    (hI : onOrbit a.middle xs (intermediate d Z) w)
    (hr : let v := secondMap s xs q p w
      Reading (assignment a.target (doubledOrbit s xs (q.1+q.2))) d.second Z.I.left
        (intermediate d Z) ⟨v,v,v⟩ v) :
    let ys := doubledOrbit s xs (q.1+q.2)
    let v := secondMap s xs q p w
    Realized a.target ys (Symplectic.full d.second (intermediate d Z)) v ∧
      Realized a.target ys ((Symplectic.target d.second).onQuotient Z.I.left) v := by
  have hb := second_dominated d a Z h hk hS he hU hI
  have hT : S.sig.kind = U.sig.kind.dual := by rw [d.tgt,dual_dual]
  exact ⟨realized a.target ⟨hr.full,Bound.output a.target hT (interpreted _ _) hb hr.full⟩,
    Bound.evaluations a.target Z.I.left hT Z.coefficient hb hr.integral⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
