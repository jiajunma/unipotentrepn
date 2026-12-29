import CombUnipotent.Annihilator.HighMatrix

/-!
# The ideal order at every dominant parameter

No nonvanishing hypothesis is needed for the first label.
For a dead second label the corresponding ideal is the unit ideal
and the converse need not hold.
-/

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

include N W Top Tw Rm BG in
theorem ideal_reach (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _))
    (h : Z.wallIdeal lam q u ≤ Z.wallIdeal lam q v) :
    reach (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
      (Z.irreducible P c lam) u v := by
  have := A.geometry.finite
  let : Fintype (R.integralGroup lam) := Fintype.ofFinite _
  obtain ⟨a,ha⟩ := Z.integral_cell P c lam u
  obtain ⟨b,hb⟩ := Z.integral_cell P c lam v
  have h₁ := (Z.survives_cell P c lam q hd b.val v hb).mpr hv
  rw [← Z.wall_ann P c lam q hd _ _ ha,← Z.wall_ann P c lam q hd _ _ hb] at h
  have h₀ := (Z.wall_live lam q a.val).mp (fun e ↦
    (Z.wall_live lam q b.val).mpr h₁ (top_unique (e ▸ h)))
  rw [wallIdeal,wallIdeal,ite_eq_left h₀,ite_eq_left h₁] at h
  exact ha.2.trans ((Z.integral_converse P c lam q hd a b h₀ h₁ h).trans hb.1)

include N W Top Tw Rm BG in
theorem ideal_to_span (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _))
    (h : Z.wallIdeal lam q u ≤ Z.wallIdeal lam q v) :
    Z.leftSpan P c lam v ≤ Z.leftSpan P c lam u := by
  rw [leftSpan,leftSpan,span_reach]
  exact Z.ideal_reach P c lam q hd u v hv h

include N W Top Tw Rm BG in
/-- The order statement on representatives, with the zero class
allowed on the left of the inclusion. -/
theorem wall_order (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _)) :
    Z.wallIdeal lam q u ≤ Z.wallIdeal lam q v ↔
      Z.leftSpan P c lam v ≤ Z.leftSpan P c lam u :=
  ⟨Z.ideal_to_span P c lam q hd u v hv,Z.span_to_ideal P c lam q hd u v⟩

include N W Top Tw Rm BG in
theorem ideal_cell (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _))
    (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _)) :
    Z.ideal (lam+q.val) u = Z.ideal (lam+q.val) v ↔ v ∈ Z.leftCell P c lam u := by
  have e : Z.wallIdeal lam q u = Z.wallIdeal lam q v ↔ v ∈ Z.leftCell P c lam u :=
    ⟨fun h ↦ ⟨Z.ideal_reach P c lam q hd u v hv h.le,
      Z.ideal_reach P c lam q hd v u hu h.ge⟩,Z.wall_ann P c lam q hd u v⟩
  simpa only [wallIdeal,ite_eq_left hu,ite_eq_left hv] using e

omit N C Top Tw Rm BG H in
include A W in
theorem live_regular (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (u : R.weyl) :
    Disjoint (R.descents lam u) (Q.wall lam q : Set _) := by
  obtain ⟨v,⟨hv,he⟩,_⟩ := W.lifting lam q hd u
  exact (A.geometry.free _ hr (show v.val (lam+q.val) = u.val (lam+q.val) from he) :
    v = u) ▸ hv

include N W Top Tw Rm BG in
theorem regular_cell (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl) :
    Z.ideal (lam+q.val) u = Z.ideal (lam+q.val) v ↔ v ∈ Z.leftCell P c lam u :=
  Z.ideal_cell P c lam q hd u v (Z.live_regular lam q hr hd u) (Z.live_regular lam q hr hd v)

include N W Top Tw Rm BG in
/-- Counting 3.12 (i)–(iii), independently of the polynomial assertion. -/
theorem lemma_3_12_ideals (u v : R.weyl) :
    (v ∈ Z.leftCell P c lam u ↔ ∃ q : Q.Q, R.RegularWeight (lam+q.val) ∧
      R.DominantWeight (lam+q.val) ∧ Z.ideal (lam+q.val) u = Z.ideal (lam+q.val) v) ∧
    (v ∈ Z.leftCell P c lam u ↔ ∀ q : Q.Q, R.RegularWeight (lam+q.val) →
      R.DominantWeight (lam+q.val) → Z.ideal (lam+q.val) u = Z.ideal (lam+q.val) v) := by
  obtain ⟨p,hr,hd⟩ := Q.regular lam A.geometry
  refine ⟨⟨fun h ↦ ⟨p,hr,hd,Z.cell_ann P c lam p hr hd u v h⟩,?_⟩,
    ⟨fun h q h₁ h₂ ↦ Z.cell_ann P c lam q h₁ h₂ u v h,
      fun h ↦ (Z.regular_cell P c lam p hr hd u v).mp (h p hr hd)⟩⟩
  rintro ⟨q,h₁,h₂,e⟩
  exact (Z.regular_cell P c lam q h₁ h₂ u v).mp e


end Standards
end BMSZ.Counting.Continuation.AV
