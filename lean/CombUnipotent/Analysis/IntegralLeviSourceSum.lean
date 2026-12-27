import CombUnipotent.Analysis.IntegralLeviWeight

/-! # A source cycle is the sum of the markings of a fibre basis -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}

variable {k : Kind} {η : G →* ℂ} {M : Type u} [AddCommGroup M] [Module (Poly V) M]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u} (T : RowTests s x)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ Y] in
theorem diagonal_sum {I : Type*} [Fintype I] (B : Module.Basis I ℂ Y)
    {w : T.rows → Module.End ℂ Y} (ε : I → T.rows → Bool)
    (h : ∀ i j, w j (B i) = bit (ε i j) • B i) (E : ILS) :
    signs T E (fun j ↦ w j) = ∑ i, generator (diagram T E (ε i)) := by
  have hs (a : T.rows → Bool) : finrank ℂ (space (fun j ↦ w j) Finset.univ a) =
      Fintype.card {i // ε i = a} := by
    have h₀ (i : I) : ε i = a ↔ ∀ j, bit (ε i j) = bit (a j) :=
      ⟨fun he j ↦ congrArg bit (congrFun he j),fun hm ↦ funext fun j ↦ bit_inj (hm j)⟩
    exact (diagonal_card B (w:=w) (a := fun i j ↦ bit (ε i j)) h a h₀)
  have he (a : T.rows → Bool) :
      Fintype.card {i // ε i = a} • generator (diagram T E a) =
        ∑ i, if ε i = a then generator (diagram T E a) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_subtype (p := fun i ↦ ε i = a) (F := inferInstance) _ (by simp)]
    simp
  rw [signs]
  simp_rw [hs,he]
  rw [Finset.sum_comm]
  simp

abbrev BasisIndex (M : Type u) [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] (x : Module.End ℂ V) := Fin (finrank ℂ (Fibre M x))

structure Splitting (d : Polarized.Compatible s u) (x : Module.End ℂ V)
    (k : Kind) (η : G →* ℂ) where
  B : Module.Basis (BasisIndex M x) ℂ (Fibre M x)
  e : BasisIndex M x → Datum s x
  scalar : ∀ i j, ∀ h : (s.rep j⁻¹).conj x = x, d.fibre h (B i) = (e i).action j • B i
  mark : BasisIndex M x → ILS
  fits : ∀ i, Fits C x (mark i)
  typed : ∀ i, MYD.Typed k (mark i)
  read : ∀ i, Reading s x (mark i) η (e i).action

theorem splitting [Module.Finite (Poly V) M] (hr : Realizes C k)
    (hx : x ∈ C.p) (hn : IsNilpotent x) (hnm : Normal s η) (hc : Correction s η)
    (ha : d.Algebraic) (had : FibreAdmissible d x) : Nonempty (Splitting d x k η) := by
  obtain ⟨B,e,h⟩ := admissible_basis hr hx hn hnm ha had
  choose E hE hf ht using fun i ↦ (e i).read hr hx hn hc
  refine ⟨⟨B,e,?_,E,hf,ht,fun i ↦ (hE i).some⟩⟩
  intro i j hj
  have hu : (s.rep j).conj x = x := by
    rw [map_inv] at hj
    exact ((s.rep j).conj.symm_apply_eq.mp hj).symm
  exact h i j (Central.of_conj (s.compact j) hu)

omit [FiniteDimensional ℂ V] in
theorem Splitting.source_term {xs : DualPart} {O : OrbitRanks V xs} (A : Indexed s O)
    (i : O.points) (L : Splitting d (O.matrix i) k η) (hr : Realizes C k) :
    A.term η d i = ∑ j, generator (L.mark j) := by
  let T := A.tests i
  let w (l) := Cycle.scalar T η l • d.fibre (fixes T l)
  have he (j l) : w l (L.B j) = bit (pattern T (L.mark j) l) • L.B j := by
    change Cycle.scalar T η l • d.fibre (fixes T l) (L.B j) = _
    rw [L.scalar,Datum.test _ (L.read j) T l,Cycle.scalar,smul_smul,← mul_assoc,← map_mul,
      inv_mul_cancel,map_one,one_mul]
  change signs T (A.base i) (fun l ↦ w l) = _
  rw [diagonal_sum T L.B (w := w) (fun j ↦ pattern T (L.mark j)) he]
  exact Finset.sum_congr rfl (fun j _ ↦ by
    rw [generator,diagram_pattern T hr (A.fits i) (L.fits j) (L.typed j)];rfl)

end BMSZ.Analysis.SectionTen.Moment.Cycle
