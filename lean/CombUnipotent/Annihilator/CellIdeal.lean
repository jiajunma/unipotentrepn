import CombUnipotent.Annihilator.ReverseOrder

/-! # Counting 3.17 and 3.18 on the surviving left cells -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]
  [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
  [Top : BMSZ.LocalAssumptions.VermaTop Z]
  [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]
  [BG : BMSZ.LocalAssumptions.ProjectiveHigh Z P c]

variable (q : Q.Q) (hd : R.DominantWeight (lam+q.val))

/-- The domain of (3.12) consists of actual subsets of the Weyl group. -/
def liveCells : Set (Set R.weyl) :=
  {S | ∃ u, S = Z.leftCell P c lam u ∧ Disjoint (R.descents lam u) (Q.wall lam q : Set _)}

def cellLabel (L : Z.liveCells P c lam q) : R.weyl := Classical.choose L.prop

omit N W Top Tw Rm BG in
theorem label_spec (L : Z.liveCells P c lam q) :
    L.val = Z.leftCell P c lam (Z.cellLabel P c lam q L) ∧
    Disjoint (R.descents lam (Z.cellLabel P c lam q L)) (Q.wall lam q : Set _) :=
  Classical.choose_spec L.prop

omit N W Top Tw Rm BG in
theorem left_eq {u v : R.weyl} (h : v ∈ Z.leftCell P c lam u) :
    Z.leftCell P c lam u = Z.leftCell P c lam v :=
  Set.ext fun _ ↦ ⟨fun e ↦ ⟨h.2.trans e.1,e.2.trans h.1⟩,fun e ↦ ⟨h.1.trans e.1,e.2.trans h.2⟩⟩

/-- The forward map uses the chosen representative. -/
def cellIdeal (L : Z.liveCells P c lam q) :
    {J // PrimitiveAt (c.χ (lam+q.val)) J} :=
  ⟨Z.ideal (lam+q.val) (Z.cellLabel P c lam q L),Z.primitive c A.centre.2 _ _⟩

omit N Top BG in
include W H Tw hd in
theorem cellIdeal_eq (L : Z.liveCells P c lam q) (u : R.weyl) (hu : u ∈ L.val) :
    (Z.cellIdeal P c lam q L).val = Z.wallIdeal lam q u := by
  obtain ⟨he,hv⟩ := Z.label_spec P c lam q L
  rw [he] at hu
  rw [← Z.wall_ann P c lam q hd _ u hu,wallIdeal,ite_eq_left hv]
  rfl

omit N Top BG in
include W H Tw hd in
theorem cellIdeal_live (L : Z.liveCells P c lam q) (u : R.weyl) (hu : u ∈ L.val) :
    (Z.cellIdeal P c lam q L).val = Z.ideal (lam+q.val) u := by
  rw [Z.cellIdeal_eq P c lam q hd L u hu]
  obtain ⟨he,hv⟩ := Z.label_spec P c lam q L
  rw [he] at hu
  rw [wallIdeal,ite_eq_left ((Z.survives_cell P c lam q hd _ u hu).mp hv)]

include N W Top Tw Rm BG hd in
theorem cellIdeal_injective : Function.Injective (Z.cellIdeal P c lam q) := by
  intro L L' he
  obtain ⟨a,ha⟩ := Z.label_spec P c lam q L
  obtain ⟨b,hb⟩ := Z.label_spec P c lam q L'
  exact Subtype.ext (a.trans ((Z.left_eq P c lam
    ((Z.ideal_cell P c lam q hd _ _ ha hb).mp (congrArg Subtype.val he))).trans b.symm))

variable [D₀ : BMSZ.LocalAssumptions.Duflo Z]

omit N Top BG in
include D₀ W H Tw hd in
theorem cellIdeal_surjective : Function.Surjective (Z.cellIdeal P c lam q) := by
  intro J
  obtain ⟨u,hu,he⟩ := (Z.primitive_iff_live c lam q hd J.val).mp J.prop
  let L : Z.liveCells P c lam q := ⟨Z.leftCell P c lam u,u,rfl,hu⟩
  exact ⟨L,Subtype.ext ((Z.cellIdeal_live P c lam q hd L u ⟨.refl,.refl⟩).trans he)⟩

include N W Top Tw Rm BG D₀ hd in
/-- Counting Corollary 3.17. Surjectivity uses Duflo. The other
direction uses the test with one projective summand. -/
theorem cor_3_17 : Function.Bijective (Z.cellIdeal P c lam q) :=
  ⟨Z.cellIdeal_injective P c lam q hd,Z.cellIdeal_surjective P c lam q hd⟩

/-- The bijection (3.12), with a genuine inverse. -/
def cellEquiv : Z.liveCells P c lam q ≃ {J // PrimitiveAt (c.χ (lam+q.val)) J} :=
  Equiv.ofBijective (Z.cellIdeal P c lam q) (Z.cor_3_17 P c lam q hd)

def idealCell (J : {J // PrimitiveAt (c.χ (lam+q.val)) J}) : Z.liveCells P c lam q :=
  (Z.cellEquiv P c lam q hd).symm J

theorem idealCell_eq (J : {J // PrimitiveAt (c.χ (lam+q.val)) J}) :
    Z.cellIdeal P c lam q (Z.idealCell P c lam q hd J) = J :=
  (Z.cellEquiv P c lam q hd).apply_symm_apply J

theorem cellIdeal_inverse (L : Z.liveCells P c lam q) :
    Z.idealCell P c lam q hd (Z.cellIdeal P c lam q L) = L :=
  (Z.cellEquiv P c lam q hd).symm_apply_apply L


end Standards
end BMSZ.Counting.Continuation.AV
