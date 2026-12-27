import CombUnipotent.Analysis.IntegralFockDoublePower

/-! # The odd orthogonal mate and the symplectic multiplier -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two
open SectionTen.Moment.Fock.Schrodinger.Half

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]
  [IsTopologicalGroup K] [LocallyCompactSpace G]
  (hf : (X.cover.proj.ker : Set G).Finite) (hM : a.kind = .M)

def trivialMotion {l : ℕ} (A : Canonical.Action G l) : Canonical.Action Unit l where
  e _ := A.e 1
  one := A.one
  mul _ _ x := by simp only [A.one]
  cont _ := continuous_const
  positive _ := A.positive 1

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem trivial_sym {l : ℕ} (A : Canonical.Action G l) (q : Unit) (z) :
    ((trivialMotion A).lift q).sym z = z := by
  exact ((trivialMotion A).sym q z).trans ((A.sym 1 z).symm.trans (A.sym_one z))

def oddMate : Signature := ⟨.B,0,1,rfl⟩

include hM in
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem oddMotion : ∃ (l : ℕ) (Y : Defining.{0} oddMate (fun _ : Unit ↦ 0)),
    Polar.Lie.Matched Y.space oddMate ∧ Nonempty (DualMotion X.defining Y l) := by
  obtain ⟨Y,hY⟩ := passive_exists oddMate
  have ht : Fock.Matching a oddMate := .inl (by rw [hM]; rfl)
  have h := matching_howe X.matched hY ht
  obtain ⟨l,⟨F⟩⟩ := matched_adapted X.matched hY h
  let T := firstAction (D := X) (X := Y) hY (matching_copies ht) F
  refine ⟨l,Y,hY,⟨⟨h,F,T,trivialMotion T,?_,?_⟩⟩⟩
  · intro g x z
    exact (T.sym g _).trans (F.canonical_point (pair h (X.defining.data.rep g) 1) rfl x z)
  intro q x z
  have e : Y.data.rep q = 1 := Y.data.rep.map_one
  rw [trivial_sym,e]
  exact congrArg (fun p ↦ Symplectic.point p z) (F.injective ((F.act_vec _ x).trans rfl)).symm

include hf hM in
theorem symplectic_square :
    ∃ (l : ℕ) (A : Canonical.Action G l) (S : A.multiplier.Square),
      (∀ k : Kernel.compact X.defining.data.rep, S.value k = gradeDet X.defining k) ∧
      ∀ k ∈ Kernel.compact X.defining.data.rep, (A.lift k).UnitaryFrame := by
  obtain ⟨l,Y,hY,⟨R⟩⟩ := X.oddMotion hM
  have : Finite X.defining.data.rep.ker := X.finite_defining hf
  have hm (g k : G) (hk : k ∈ Kernel.compact X.defining.data.rep) :
      factor R.first R.onFirst (g*k) = factor R.first R.onFirst g * factor R.first R.onFirst k := by
    refine factor_mul _ _ (R.first_unitary k hk) ?_ ?_
    · rw [DualMotion.onFirst,DualMotion.onFirst,DualMotion.onFirst,map_mul,← pair_mul,one_mul]
    exact X.defining.space.howeAction_mem_compactGroup Y.space R.howe
      (a := (X.defining.data.rep k).val) (b := (1 : Y.space.realGroup).val)
      hk Y.space.compactGroup.one_mem
  have hs (k : Kernel.compact X.defining.data.rep) :
      gradeDet X.defining k * factor R.first R.onFirst k = 1 := by
    have hd : X.defining.space.d = -1 := by
      rw [show X.defining.space.d = _ from X.matched.d,Polar.Lie.grading,hM]
    have he := Fock.inv_left R.howe (X.defining.data.rep k) k.property hd
    rw [hY.signature] at he
    change _ = _ ^ ((1:ℤ) - 0) at he
    rw [sub_zero,zpow_one] at he
    rw [factor_compact _ _ _ (R.first_unitary _ k.property),gradeDet,← he]
    exact det_inverse R.howe _ _ _ _
  obtain ⟨S,hS⟩ := X.square_of_compact hf R.first _ R.first_unitary hm
    (fun U ↦ R.advance_first U X.inverter_matrix) hs
  exact ⟨l,R.first,S,hS,R.first_unitary⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
