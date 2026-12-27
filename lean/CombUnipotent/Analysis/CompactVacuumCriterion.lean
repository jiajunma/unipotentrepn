import CombUnipotent.Analysis.CompactVacuumData

/-! # Necessity of the phase data and equivalence with the normalization -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


namespace Fock

theorem real_orth_grade {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
    {x : V} {u : ℂ} (hu : u = 1 ∨ u = -1) (hx : Inactive.RealUnit C u x) : C.d = 1 := by
  have he := C.L_sq x
  rw [hx.grade,map_smul,hx.grade,smul_smul,mul_self_eq_one_iff.mpr hu] at he
  by_contra hn
  exact smul_ne_zero (sub_ne_zero.mpr hn) (Inactive.unit_ne hx.unit) (by
    rw [sub_smul,he,sub_self])

theorem components_of_value (p : Standard A)
    (f : H → ℂ)
    (hf : ¬unitaryGrade S.kind → ∀ k ∈ Kernel.compact A.data.rep, f k = 1) : Components A f := by
  rintro _ u hu ⟨x,hx⟩
  have hd := real_orth_grade hu hx
  have hn : ¬unitaryGrade S.kind := fun e ↦ by
    have := (p.line.phase e).symm.trans hd
    norm_num at this
  obtain ⟨k,hk,h⟩ := hx.reflection hd (Inactive.sign_real hu)
  obtain ⟨z,rfl⟩ := p.onto k
  exact ⟨x,hx,z,hk,h,hf hn z hk⟩

variable {l : ℕ} [TopologicalSpace H] [TopologicalSpace G]
  {B : Oscillator (H × G) l} (D : DualPair A X B)
  (p : Standard A) (q : Standard X) (ht : Matching S T)
  (a : CompactLine A) (b : CompactLine X)

theorem trivial_left (e : Normalized B a b) (hn : ¬unitaryGrade S.kind)
    (k : H) (hk : k ∈ Kernel.compact A.data.rep) : B.vacuum (k,1) = 1 := by
  rw [e.value hk (Kernel.compact _).one_mem,zeta,b.one,exponent_zero hn,neg_zero,
    zpow_zero,one_zpow,one_mul]

theorem trivial_right (e : Normalized B a b) (hn : ¬unitaryGrade T.kind)
    (k : G) (hk : k ∈ Kernel.compact X.data.rep) : B.vacuum (1,k) = 1 := by
  rw [e.value (Kernel.compact _).one_mem hk,zeta,a.one,exponent_zero hn,zpow_zero,one_zpow,one_mul]

include p q ht in
theorem of_normalized (e : Normalized B a b) : Data D where
  square k l hk hl := by
    rw [e.value (h:=k) (g:=l) hk hl]
    exact zeta_square D.howe p.matched q.matched ht a b (k:=k) (l:=l) hk hl
  first := components_of_value p _ (trivial_left a b e)
  last := components_of_value q _ (trivial_right a b e)
  zeroFirst _ hm z hz hn := by
    change B.vacuum (z,1) = _
    rw [e.value (ker_compact hz) (Kernel.compact _).one_mem,zeta,a.deck hm hz hn,b.one,
      one_zpow,mul_one]
  zeroLast _ hm z hz hn := by
    change B.vacuum (1,z) = _
    rw [e.value (Kernel.compact _).one_mem (ker_compact hz),zeta,b.deck hm hz hn,a.one,
      one_zpow,one_mul]

include p q ht in
theorem normalized_iff : Normalized B a b ↔ Data D :=
  ⟨of_normalized D p q ht a b,Data.normalized p q ht a b⟩

include p q ht in
theorem canonical_iff : Normalized B p.line q.line ↔ Data D :=
  normalized_iff D p q ht p.line q.line

end Fock
end BMSZ.Analysis.Symplectic.Two
