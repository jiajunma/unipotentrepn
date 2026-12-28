import CombUnipotent.Theory.SiegelRankOneRallis

/-! # Creation words span a dense subspace of the given Schwartz model -/

noncomputable section

namespace BMSZ.Theory.SiegelCircle
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {hd : P.IsHoweDual Q} {l : ℕ} (D : Adapted (P.howeSpace Q hd) l)

/-- Number of creation operators applied to the vacuum. -/
inductive Word : ℕ → Model l → Prop
  | empty : Word 0 (Vacuum.vector l)
  | cons (w : V →ₗ[ℂ] W) (hw : w ∈ P.creation Q) {n : ℕ} {x : Model l}
      (h : Word n x) : Word (n+1) (op D w x)

def words : Submodule ℂ (Model l) :=
  Submodule.span ℂ {x | ∃ n, Word D n x}

theorem mem {n : ℕ} {x : Model l} (h : Word D n x) : x ∈ words D :=
  Submodule.subset_span ⟨n,h⟩

theorem insert {w} (hw : w ∈ P.creation Q) : words D ≤ (words D).comap (op D w) := by
  apply Submodule.span_le.mpr
  rintro x ⟨n,h⟩
  exact mem D (.cons w hw h)

theorem commute (w y : V →ₗ[ℂ] W) (x : Model l) :
    op D w (op D y x) = op D y (op D w x) +
      (2*I*(P.howeSpace Q hd).B w y) • x := by
  have he := LinearMap.congr_fun (ccr D rfl w y) x
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,one_apply_eq_self] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

theorem remove {w} (hw : w ∈ P.polarization Q) :
    words D ≤ (words D).comap (op D w) := by
  apply Submodule.span_le.mpr
  rintro x ⟨n,h⟩
  change op D w x ∈ words D
  induction h with
  | empty =>
    rw [kills D ((P.mem_polarization_iff_eigen Q w).mp hw)]
    exact Submodule.zero_mem _
  | cons y hy h ih =>
    rw [commute]
    exact Submodule.add_mem _ (insert D hy ih) (Submodule.smul_mem _ _ (mem D h))

theorem stable (w : V →ₗ[ℂ] W) (x : Model l) (hx : x ∈ words D) :
    op D w x ∈ words D := by
  have ht : w ∈ P.polarization Q ⊔ P.creation Q := by
    rw [(P.isCompl_polarization_creation Q hd).sup_eq_top]
    trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
  rw [map_add,LinearMap.add_apply]
  exact Submodule.add_mem _ (remove D ha hx) (insert D hb hx)

theorem dense : Dense (words D : Set (Model l)) := by
  refine Moment.Fock.Packets.dense (mem D .empty) fun v u hu ↦ ?_
  exact (show op D (D.vec (Symplectic.join 0 v)) u = momentum v u from
    LinearMap.congr_fun (momentum_axis D v) u) ▸ stable D _ _ hu

end BMSZ.Theory.SiegelCircle
