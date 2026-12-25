import CombUnipotent.CountingProof.PieriParameters

/-!
# Counting Proposition 8.6, from Pieri summands to the six counts

The Weyl character formulas, coherent continuation and the identification
of the relevant orbit are inputs. After (8.16), the remaining summands
are paths in the Young lattice. Their multiplicities are proved here.
-/

namespace BMSZ.Counting.Pieri
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit

variable {xs : DualPart} {s : Kind} {γ : RootType}

abbrev OrdinaryAt (γ : RootType) (p : Pair) (z : Signs) :=
  {t : Ordinary γ p.1 p.2 // signature t = z}

abbrev SelectedAt (xs : DualPart) (γ : RootType) (z : Signs) :=
  Σ u : Selected xs γ, OrdinaryAt γ (shapes xs γ u.val) z

/-- There is a single lift at a diagonal label and two otherwise. -/
abbrev OverClasses (xs : DualPart) (z : Signs) :=
  Σ a : Classes xs, Σ p : Orderings a.val, OrdinaryAt .M p.val z

def selectedEquiv (xs : DualPart) (γ : RootType) (z : Signs) :
    FixedFamily xs γ z ≃ SelectedAt xs γ z where
  toFun a :=
    ⟨a.val.1,fixed _ _ _ z ⟨a.val.2,a.prop⟩⟩
  invFun t :=
    ⟨⟨t.1,((fixed _ _ _ z).symm t.2).val⟩,((fixed _ _ _ z).symm t.2).prop⟩
  left_inv := by
    rintro ⟨⟨u,a⟩,ha⟩
    simp
  right_inv := by
    rintro ⟨u,t⟩
    simp

/-- The good indices *before* turning paths into paintings. -/
def Good (xs : DualPart) (s : Kind) (z : Signs) : Type :=
  match s with
  | .B => SelectedAt xs .Bplus z ⊕ SelectedAt xs .Bminus z
  | .C => SelectedAt xs .C z
  | .D => SelectedAt xs .D z
  | .M => OverClasses xs z
  | .Cstar => {t : AllC xs // signC t.2 = z}
  | .Dstar => {t : AllD xs // signD t.2 = z}

noncomputable def goodEquiv (h : OrbitInput xs (root s)) (z : Signs) :
    FamilyAt xs s z ≃ Good xs s z :=
  match s with
  | .B => Equiv.sumCongr (selectedEquiv _ _ _) (selectedEquiv _ _ _)
  | .C => selectedEquiv _ _ _
  | .D => selectedEquiv _ _ _
  | .M => (selectedEquiv _ _ _).trans (regroup h.parity (fun p ↦ OrdinaryAt .M p z))
  | .Cstar => (allC h z).symm
  | .Dstar => (allD h z).symm

def Indices (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) : Type :=
  if Relevant xs s z i then
    BadPath (badDiagram h) s × Good (good xs s) s (reduced xs s z)
  else Empty

/-- Multiplicity indices after (8.16) and the Pieri rule. -/
noncomputable def prop_8_6 (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Indices h z i ≃ Coherent h z i := by
  unfold Indices Coherent
  split
  · exact Equiv.prodCongr (badEquiv _ _).symm (goodEquiv (s := s) h.good _).symm
  · exact Equiv.refl _

theorem card_indices (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (Indices h z i) = count xs s z i :=
  (Nat.card_congr (prop_8_6 h z i)).trans (count_spec h z i).symm

/-- The coherent continuation input can be supplied directly as a
multiplicity of the paths, without any count of paintings. -/
theorem count_of_branching (h : DualOrbit xs (root s)) {z : Signs} (hz : Form xs s z)
    (i : Branch) {U : Type*} (branching : Nat.card U = Nat.card (Indices h z i)) :
    count? xs s z i = some (Nat.card U) := by
  rw [count?,ite_eq_left ⟨h,hz⟩,branching,card_indices]

end BMSZ.Counting.Pieri
