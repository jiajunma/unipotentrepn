import CombUnipotent.Analysis.IntegralLeviUpper

/-! # Irreducible admissible isotropy representations are lines -/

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


namespace AdmissibleSpace
variable {k : Kind} (R : AdmissibleSpace s x Y)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ Y] in
theorem probes (T : RowTests s x) :
    System (fun i ↦ R.rep (rowLift T i)) where
  add _ := map_add _
  scalar _ := map_smul _
  square i v := by
    have he : rowLift T i * rowLift T i = 1 := by
      apply Subtype.ext
      change s.rep (T.lift i) * s.rep (T.lift i) = 1
      rw [← map_mul,T.square,map_one]
    rw [← mul_apply_eq_comp,← map_mul,he,map_one,one_apply_eq_self]
  commute i j v := by
    have he : rowLift T i * rowLift T j = rowLift T j * rowLift T i := by
      apply Subtype.ext
      change s.rep (T.lift i) * s.rep (T.lift j) = s.rep (T.lift j) * s.rep (T.lift i)
      rw [← map_mul,← map_mul,T.commute]
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,he]

theorem basis (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x) :
    ∃ (B : Module.Basis (Fin (finrank ℂ Y)) ℂ Y) (e : Fin (finrank ℂ Y) → Datum s x),
      ∀ i g, R.rep g (B i) = (e i).twist g • B i := by
  obtain ⟨T⟩ := row_tests s hx hn
  obtain ⟨B,hB⟩ := (R.probes T).basis
  choose e he using fun i ↦ R.datum T hr hx hn (B i) (B.ne_zero i) (hB i)
  exact ⟨B,e,he⟩

def Irreducible := Nontrivial Y ∧
  ∀ Z : Submodule ℂ Y, (∀ g, ∀ y ∈ Z, R.rep g y ∈ Z) → Z = ⊥ ∨ Z = ⊤

theorem irreducible_iff (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x) :
    R.Irreducible ↔ finrank ℂ Y = 1 := by
  constructor
  · rintro ⟨hY,h⟩
    obtain ⟨B,e,hB⟩ := R.basis hr hx hn
    let i : Fin (finrank ℂ Y) := ⟨0,Module.finrank_pos⟩
    have ht : (ℂ ∙ B i) = ⊤ := by
      refine (h _ ?_).resolve_left (mt Submodule.span_singleton_eq_bot.mp (B.ne_zero i))
      intro g y hy
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul,hB]
      exact Submodule.mem_span_singleton.mpr ⟨_,mul_smul c _ _⟩
    have hh := finrank_span_singleton (K := ℂ) (B.ne_zero i)
    rwa [ht,finrank_top] at hh
  intro h
  refine ⟨Module.finrank_pos_iff.mp (by rw [h];exact zero_lt_one),fun Z _ ↦ ?_⟩
  by_cases hz : finrank ℂ Z = 0
  · exact Or.inl (Submodule.finrank_eq_zero.mp hz)
  exact Or.inr (Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le Z;omega))

theorem line (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x) (h : R.Irreducible) :
    ∃! e : Datum s x, ∀ g y, R.rep g y = e.twist g • y := by
  obtain ⟨B,e,hB⟩ := R.basis hr hx hn
  have h₁ := (R.irreducible_iff hr hx hn).mp h
  let i : Fin (finrank ℂ Y) := ⟨0,by omega⟩
  refine ⟨e i,?_,?_⟩
  · intro g y
    have he : R.rep g = (e i).twist g • 1 := by
      apply B.ext
      intro j
      have hh : j = i := Fin.ext (by omega)
      rw [hh,hB,LinearMap.smul_apply,one_apply_eq_self]
    rw [he,LinearMap.smul_apply,one_apply_eq_self]
  intro d hd
  apply Datum.ext
  apply MonoidHom.ext
  intro g
  exact smul_left_injective ℂ (B.ne_zero i) ((hd g _).symm.trans (hB i g))

end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
