import CombUnipotent.Cartans.PacketSourceCells

/-! # From primitive ideals and two-sided cells to the packet count -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit

open Module Representation Wall

variable {P : Packet} {D : P.Rows} {E : D.RegularInput} {B : Out E}

section Zeros

variable {R V : Type} [Ring R] (σ : R → V → ℂ)

/-- Common zero set of the principal symbols of the elements of an ideal. -/
def zeros (I : TwoSidedIdeal R) : Set V := {v | ∀ x ∈ I, σ x v = 0}

theorem reverse {I J : TwoSidedIdeal R} (h : I ≤ J) : zeros σ J ⊆ zeros σ I :=
  fun _ hv x hx ↦ hv x (h hx)

end Zeros

abbrev atRoot (D : P.Rows) (j : P.J) := D.highest.comparison.walls.walls j

/-- The enveloping algebra and regular and singular modules come from the
same highest weight comparison. The only tensor estimate concerns a whole
tensor product by a finite dimensional representation. -/
structure Geometry (M : B.Maximal) where
  V : Type
  symbol : D.highest.R → V → ℂ
  orbit : P.Ω → Set V
  cut (l) : P.allowed l ↔ ∃ s, P.special s ∧ P.family l = P.family s ∧
    orbit (P.family s) ⊆ zeros symbol (E.Y M.t).ann
  regular (k) : zeros symbol (D.highest.comparison.B k).ann = orbit (family D k)
  singular : zeros symbol (E.Y M.t).ann = orbit (family D M.t)
  ordinary (j k) : zeros symbol ((atRoot D j).B k).ann = orbit (family D k)
  wall (j k) : Nontrivial ((atRoot D j).Y k).V →
    zeros symbol ((atRoot D j).Y k).ann = orbit (family D k)
  vanish (j k) : Subsingleton ((atRoot D j).Y k).V →
    rightAction D (P.simple j) (D.highest.c k) = -D.highest.c k
  tensor (j k) (h : Nontrivial ((atRoot D j).Y k).V) :
    zeros symbol ((atRoot D j).highFormula k h).T.ann ⊆
      zeros symbol ((atRoot D j).Y k).ann

namespace Geometry

variable {M : B.Maximal} (A : Geometry M) (C : Cells D)

include C in
/-- Cutoff by the orbit attached to the unique special representation. -/
theorem cut_iff (l : P.L) :
    P.allowed l ↔ A.orbit (P.family l) ⊆ A.orbit (family D M.t) := by
  rw [A.cut,← A.singular]
  constructor
  · rintro ⟨s,_,he,h⟩
    rwa [he]
  · intro h
    obtain ⟨z,hz⟩ := C.cover l
    exact ⟨_,D.highest.order.distinguished z,hz,hz ▸ h⟩

theorem simple_step (j : P.J) (k l : Vertex D)
    (h : D.highest.c.repr (rightAction D (P.simple j) (D.highest.c k)) l ≠ 0) :
    A.orbit (family D l) ⊆ A.orbit (family D k) := by
  rcases subsingleton_or_nontrivial ((atRoot D j).Y k).V with hd | hd
  · by_cases he : k = l
    · rw [he]
    · rw [A.vanish j k hd] at h
      simp [he] at h
  let f := (atRoot D j).highFormula k hd
  have hl : (Sum.inl l) ∈ f.factors := mem_project.mp ((f.vogan.support l).mp h)
  have ha : f.T.ann ≤ ((atRoot D j).B l).ann := f.series.lower _ hl
  rw [← A.ordinary j l,← A.wall j k hd]
  exact (reverse A.symbol ha).trans (A.tensor j k hd)

theorem right_step (k l : Vertex D) (h : edge (rightAction D) D.highest.c k l) :
    A.orbit (family D l) ⊆ A.orbit (family D k) := by
  let S := {i | A.orbit (family D i) ⊆ A.orbit (family D k)}
  obtain ⟨g,hg⟩ := h
  have hs (g : P.G) : ∀ x ∈ basal D.highest.c S, rightAction D g x ∈ basal D.highest.c S := by
    refine Cartans.OrbitTable.generators_induction D.highest.comparison.walls.generates
      (fun u ↦ ∀ x ∈ basal D.highest.c S, rightAction D u x ∈ basal D.highest.c S) ?_ ?_ ?_ g
    · rintro _ ⟨j,rfl⟩
      exact basis_stable fun i hi t ht ↦ (A.simple_step j i t ht).trans hi
    · intro x hx
      rw [map_one]
      exact hx
    · intro u v hu hv x hx
      rw [map_mul]
      exact hu _ (hv x hx)
  exact (in_basal _ _ _).mp (hs g _ (basic _ (show k ∈ S from Set.Subset.rfl))) l hg

theorem monotone (k l : Vertex D) (h : reach (realize D.highest.Y) D.highest.c k l) :
    A.orbit (family D l) ⊆ A.orbit (family D k) := by
  rw [← mixed] at h
  induction h with
  | refl => exact Set.Subset.rfl
  | @tail i j _ he ih =>
    apply Set.Subset.trans _ ih
    rcases he with he | he
    · rw [← A.regular j,← A.regular i]
      exact reverse _ ((D.highest.comparison.order _ _).mpr (.single he))
    · exact A.right_step _ _ he

include A C in
theorem familyOrder : P.FamilyOrder := by
  refine ⟨⟨C.families,rfl,rfl⟩,?_⟩
  intro a b hab ha
  obtain ⟨k,t,hk,ht,h⟩ := C.read a b hab
  rw [A.cut_iff C] at ha ⊢
  rw [← D.highest.order.covers _ _ hk] at ha
  rw [← D.highest.order.covers _ _ ht]
  exact (A.monotone k t h).trans ha

include C in
theorem maximum (l : P.L) (hl : weight P.res P.φ l ≠ 0) :
    P.family l ≤ family D M.t := by
  obtain ⟨k,hk,he⟩ := B.lift C.complete l hl
  rw [he]
  exact D.highest.order.order _ _ (M.reaches_top k hk)

/-- Hotta's dimension formula (3.15), in the form not involving
truncated subtraction. Only dimensions of closures are used. -/
def Hotta : Prop :=
  ∃ (dim : Set A.V → ℕ) (N : ℕ), Monotone dim ∧
    ∀ z, dim (A.orbit (P.family (headLabel D z))) + 2 * C.fake (headLabel D z) = 2 * N

/-- On stabilizer constituents the dimension cutoff is already sharp. -/
theorem top_iff (hh : A.Hotta C) (l : P.L) (hl : weight P.res P.φ l ≠ 0) :
    P.allowed l ↔ P.family l = family D M.t := by
  rw [A.cut_iff C]
  refine ⟨fun h ↦ ?_,fun he ↦ by rw [he]⟩
  obtain ⟨dim,N,hd,hdim⟩ := hh
  obtain ⟨z,hz⟩ := C.cover l
  rcases (maximum (M := M) C l hl).eq_or_lt with he|he
  · exact he
  rw [hz] at h he
  have hlt := C.strict (headLabel D z) (headLabel D M.t.1)
    (D.highest.order.distinguished z) he
  have hle : dim (A.orbit (P.family (headLabel D z))) ≤
      dim (A.orbit (P.family (headLabel D M.t.1))) := hd h
  have hzdim := hdim z
  have htdim := hdim M.t.1
  omega

include C in
/-- The degree minimum dictated by the actual stabilizer belongs to
the maximal primitive ideal. -/
theorem top_degree {m : P.L} {u v : Pair} {c d : Branch}
    (he : P.code m = name P.xs P.s u v c d) (hw : weight P.res P.φ m ≠ 0)
    (hm : P.family m = family D M.t) : score P u v = threshold P := by
  obtain ⟨l,p,q,a,b,hl,hk,hs⟩ := attained P
  have hle : P.family l ≤ P.family m := by rw [hm]; exact maximum (M := M) C l hk
  exact le_antisymm ((C.compare hl he hle).1.trans_eq hs) (positive P m u v c d he hw).1

/-- The geometric equivalence in (3.23). The only multiplicity assumed
nonzero is the stabilizer multiplicity in the statement. -/
theorem geometricCut (hh : A.Hotta C) : P.GeometricCut := by
  intro l p q a b he hw
  obtain ⟨m,hm,ht⟩ := M.top_label
  obtain ⟨u,v,c,d,_,_,hu⟩ := (P.coordinates.catalogue P.res P.orbit P.i).fromLabel m
  have hle : P.family l ≤ P.family m := by rw [ht]; exact maximum (M := M) C l hw
  rw [A.top_iff C hh l hw,(positive P l p q a b he hw).2,← ht,
    ← top_degree (M := M) C hu hm ht]
  exact (C.compare he hu hle).2.symm

/-- Retains the same regular and singular packet data in both comparisons. -/
theorem count (hh : A.Hotta C) (dual : ∀ z, Nonempty (P.DualCell z)) (formula : D.Formula) :
    Nat.card P.U = Counting.count P.xs P.s P.z P.i :=
  RegularCharacters.count (P := P) ⟨D,⟨E⟩,dual,⟨formula⟩⟩
    (A.familyOrder C) (A.geometricCut C hh)

end Geometry

end BMSZ.Theory.Packet.Source
