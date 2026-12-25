import CombUnipotent.CountingProof.Count

/-! # From the families of Counting to the parameters of Construction (3.8)

For the quaternionic types the unique marking is the empty subset.
In type B the terminal label belongs to the painting and is independent
of the determinant twist of Theorem 3.16.
-/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting Quaternionic

/-- The second factor of (3.8). -/
def Markings (dp : DualPart) (s : Kind) : Type :=
  match s with
  | .Cstar | .Dstar => Unit
  | _ => Selected dp (root s)

instance (dp : DualPart) (s : Kind) : Finite (Markings dp s) := by
  cases s <;> unfold Markings <;> dsimp only <;> infer_instance

abbrev ExtendedAt (dp : DualPart) (s : Kind) (z : Signs) :=
  SpecialAt dp s z × Markings dp s

/-- The size of the determinant factor in Theorem 3.16(b). -/
def twists (dp : DualPart) (s : Kind) : ℕ :=
  if s = .B ∨ s = .D ∧ dp ≠ [] then 2 else 1

abbrev Labels (dp : DualPart) (s : Kind) (z : Signs) :=
  ExtendedAt dp s z × Fin (twists dp s)

variable {dp : DualPart} {s : Kind} {γ : RootType}

private noncomputable def fixedOrdinary (h : GoodParity dp γ) (z : Signs) :
    FixedFamily dp γ z ≃ FixedSpecial dp γ z × Selected dp γ :=
  (fixedEquiv h z).trans (fixedSplit z)

private def fixedStarC (h : OrbitInput dp .C) (z : Signs) :
    FamilyAt dp .Cstar z ≃ SpecialAt dp .Cstar z := by
  refine (reduceSelection (γ := .C) (paintC dp) (empty_C h)).subtypeEquiv ?_
  rintro ⟨⟨w,hw⟩,t⟩
  have he := empty_C h hw t
  subst w; rfl

private def fixedStarD (h : OrbitInput dp .D) (z : Signs) :
    FamilyAt dp .Dstar z ≃ SpecialAt dp .Dstar z := by
  refine (reduceSelection (γ := .D) (paintD dp) (empty_D h)).subtypeEquiv ?_
  rintro ⟨⟨w,hw⟩,t⟩
  have he := empty_D h hw t
  subst w; rfl

/-- This equivalence respects the entire ordered signature. -/
noncomputable def extendedEquiv (h : OrbitInput dp (root s)) (z : Signs) :
    FamilyAt dp s z ≃ ExtendedAt dp s z := by
  cases s with
  | B =>
    have hp : GoodParity dp .Bplus := h.parity
    have hm : GoodParity dp .Bminus := hp
    exact (Equiv.sumCongr (fixedOrdinary hp z) (fixedOrdinary hm z)).trans
      (Equiv.sumProdDistrib _ _ _).symm
  | Cstar => exact (fixedStarC h z).trans (Equiv.prodUnique _ Unit).symm
  | Dstar => exact (fixedStarD h z).trans (Equiv.prodUnique _ Unit).symm
  | C | D | M => exact fixedOrdinary h.parity z

theorem card_extended (h : OrbitInput dp (root s)) (z : Signs) :
    Nat.card (ExtendedAt dp s z) = goodCount dp s z :=
  (Nat.card_congr (extendedEquiv h z)).symm.trans (card_family h z)

theorem card_labels (h : OrbitInput dp (root s)) (z : Signs) :
    Nat.card (Labels dp s z) = twists dp s * goodCount dp s z := by
  rw [Nat.card_prod,card_extended h,Nat.card_fin,mul_comm]

/-- The Levi parameters of Theorem 2.3. For D* we use a full orthogonal
dual orbit, i.e. the unique relevant orientation in the exceptional case. -/
def Induced (h : DualOrbit dp (root s)) (z : Signs) : Type :=
  if Fits dp s z then
    Bad.PAP (badDiagram h) s × Labels (good dp s) s (reduced dp s z)
  else Empty

theorem relevant_I (dp : DualPart) (s : Kind) (z : Signs) :
    Relevant dp s z .I ↔ Fits dp s z :=
  ⟨And.left,fun hf ↦ ⟨hf,fun _ ↦ rfl⟩⟩

/-- Keep the determinant bit at the good factor only. -/
noncomputable def inducedEquiv (h : DualOrbit dp (root s)) (z : Signs) :
    Coherent h z .I × Fin (twists (good dp s) s) ≃ Induced h z := by
  unfold Induced
  split
  · next hf =>
    exact (Equiv.prodCongr (leviEquiv h ((relevant_I _ _ _).mpr hf)) (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (extendedEquiv h.good _) (Equiv.refl _))))
  · next hf =>
    have hi := mt (relevant_I dp s z).mp hf
    rw [Coherent,ite_eq_right hi]
    exact Equiv.equivOfIsEmpty _ _

end BMSZ.Construction
