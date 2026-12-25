import CombUnipotent.Orbit.OddString
import CombUnipotent.Orbit.IndexTransport
import CombUnipotent.Orbit.RealNilpotent
import CombUnipotent.Orbit.NilpotentOrbit
import CombUnipotent.Orbit.ComplexExistence

/-! # Which orthogonal nilpotents have a determinant minus one centralizer element? -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap Analysis ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {T : Module.End ℂ V} {s : Kind}
  {U : Module.End ℂ W} {xs : DualPart} {l : ℕ}

/-- The signed string construction gives a normal form for the
original real matrix itself. -/
theorem RealElement.strings (h : RealElement C T) (hs : RowType C s 0) (ht : T^l = 0) :
    ∃ (m : ℕ) (A : StringFamily C m) (f : A.module ≃ₗ[ℂ] V),
      Conjugate A.family.space C A.X T f ∧ A.element.read m = h.read l := by
  obtain ⟨A,ha⟩ := (h.read_typed hs l).family hs
  have hp (n : ℕ) : A.element.pair n = h.pair n := by
    rw [← A.element.read_value A.nilpotent,ha,h.read_value ht]
  obtain ⟨f,hf⟩ := (real_nilpotent_iff (C := A.family.space) (D := C) rfl rfl A.element h ⟨_,A.nilpotent⟩ ⟨_,ht⟩).mpr hp
  exact ⟨_,A,f,hf,ha⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem det_aut (e : V ≃ₗ[ℂ] W) (g : V ≃ₗ[ℂ] V) :
    LinearMap.det (autEquiv e g).toLinearMap = LinearMap.det g.toLinearMap :=
  LinearMap.det_conj g.toLinearMap e

theorem real_centralizer_negative (he : C.ε = 1) (hd : C.d = 1)
    (h : RealElement C T) (hc : HasColumns T xs) :
    (∃ g ∈ realCentralizer C T, LinearMap.det g.toLinearMap = -1) ↔ ¬EvenRows xs := by
  constructor
  · rintro ⟨g,hg,hn⟩ hr
    have hh := hr.centralizer hc h.skew hg.1.1 hg.2
    norm_num [hh] at hn
  · intro hn
    have hs : RowType C .D 0 := ⟨by rw [hd,pow_zero,mul_one]; rfl,by rw [he,hd,mul_one]; rfl⟩
    obtain ⟨m,A,f,hf,ha⟩ := h.strings hs hc.kill
    have hX : HasColumns A.X xs := (Jordan.similar_iff hc).mp ⟨f.symm,hf.symm.act⟩
    obtain ⟨g,hg,hg'⟩ := A.negative_of_odd he hd hX hn
    exact ⟨autEquiv f g,hf.centralizes g hg,(det_aut f g).trans hg'⟩

/-- Transport the real reflection from an auxiliary non-quaternionic
model to an arbitrary complex symmetric space. -/
theorem complex_centralizer_negative (he : C.ε = 1) (h : T ∈ C.g) (hc : HasColumns T xs) :
    (∃ g ∈ C.isometryGroup, LinearMap.det g.toLinearMap = -1 ∧
      ∀ v, T (g v) = g (T v)) ↔ ¬EvenRows xs := by
  constructor
  · rintro ⟨g,hg,hn,hg'⟩ hr
    have hh := hr.centralizer hc h hg hg'
    norm_num [hh] at hn
  · intro hn
    have hp : Partition (orthogonal .D) xs := hc.partition h he
    obtain ⟨E,ht,hE⟩ := hp.signed rfl
    let A := RowModel.model .D (sig E)
    have hs : RowType A.space .D 0 := RowModel.type _ _
    obtain ⟨X,hx,hx',_⟩ := ht.matrix hs (RowModel.signature ht.signature).symm
    rw [hE] at hx'
    have ha : A.space.ε = 1 := hs.sign
    obtain ⟨g,hg,hg'⟩ := (real_centralizer_negative ha hs.eq_dot hx hx').mpr hn
    obtain ⟨f,hf,hf'⟩ := (nilpotent_isometry (ha.trans he.symm) hx.skew h hx').mpr hc
    refine ⟨autEquiv f g,?_,(det_aut f g).trans hg',?_⟩
    · intro x y
      obtain ⟨x,rfl⟩ := f.surjective x
      obtain ⟨y,rfl⟩ := f.surjective y
      rw [aut_apply,aut_apply,hf,hf,hg.1.1]
    · intro x
      obtain ⟨x,rfl⟩ := f.surjective x
      rw [aut_apply,hf',hf',aut_apply,hg.2]

end BMSZ.Orbit
