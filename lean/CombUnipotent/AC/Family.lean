import CombUnipotent.AC.Profile
import CombUnipotent.Orbit.ComplexExistence
import CombUnipotent.Orbit.NilpotentOrbit
import CombUnipotent.Classical.Models

/-! # Skew lines on a fixed form and specialization at every orbit point

The auxiliary summands use Cartan square equal to the symmetry sign. Only the symmetry sign is
transported to the requested classical space, by a complex isometry.
-/

noncomputable section
namespace BMSZ.AC.Rows
open Module LinearMap Orbit Orbit.Levi ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} {o : Bool}
  {s t r : Multiset ℕ} {x : Module.End ℂ V} {y : Module.End ℂ W}

/-- Rank equations include power zero and imply nilpotence. -/
def Profile (x : Module.End ℂ V) (s : Multiset ℕ) : Prop :=
  ∀ j, powerRank x j = residual s j

/-- A skew line with the smaller shape at zero and the larger one everywhere
else. A constant line is permitted. -/
def Family (o : Bool) (s t : Multiset ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (P : ClassicalSpace V) (x d : Module.End ℂ V),
    P.ε = (if o then 1 else -1) ∧ P.d = (if o then 1 else -1) ∧ x ∈ P.g ∧ d ∈ P.g ∧
      Profile x s ∧ ∀ z : ℂ, z ≠ 0 → Profile (x + z • d) t

theorem skew_sum (hx : x ∈ P.g) (hy : y ∈ Q.g)
    (he : Q.ε = P.ε) (hd : Q.d = P.d) :
    x.prodMap y ∈ (P.signedSum Q he hd).g := by
  intro a b
  change P.B (x a.1) b.1 - Q.B (y a.2) b.2 + (P.B a.1 (x b.1) - Q.B a.2 (y b.2)) = 0
  rw [sub_add_sub_comm, hx a.1 b.1, hy a.2 b.2, sub_zero]

theorem Profile.sum [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hx : Profile x s) (hy : Profile y t) : Profile (x.prodMap y) (s+t) := by
  intro j
  have he : (x.prodMap y)^j = (x^j).prodMap (y^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, prodMap_mul, pow_succ, pow_succ]
  rw [residual_add, ← hx j, ← hy j]
  unfold powerRank
  rw [he, range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]

set_option maxHeartbeats 600000 in
theorem Family.add {u : Multiset ℕ} (h : Family o s t) (k : Family o r u) :
    Family o (s+r) (t+u) := by
  obtain ⟨V, _, _, _, P, x, d, he, hd, hx, h₁, hs, ht⟩ := h
  obtain ⟨W, _, _, _, Q, y, e, he', hd', hy, h₂, hr, hu⟩ := k
  have a := he'.trans he.symm
  have b := hd'.trans hd.symm
  refine ⟨V × W, inferInstance, inferInstance, inferInstance, P.signedSum Q a b, x.prodMap y,
    d.prodMap e, he, hd, skew_sum hx hy a b, skew_sum h₁ h₂ a b, hs.sum hr, ?_⟩
  intro z hz
  have eprod : x.prodMap y + z • d.prodMap e = (x + z • d).prodMap (y + z • e) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [eprod]
  exact (ht z hz).sum (hu z hz)

theorem Family.relabel {u : Multiset ℕ} (h : Family o s t)
    (a : ∀ j, residual s j = residual r j) (b : ∀ j, residual t j = residual u j) :
    Family o r u := by
  obtain ⟨V, _, _, _, P, x, d, he, hd, hx, h₁, hs, ht⟩ := h
  exact ⟨V, inferInstance, inferInstance, inferInstance, P, x, d, he, hd, hx, h₁,
    fun j ↦ (hs j).trans (a j), fun z hz j ↦ (ht z hz j).trans (b j)⟩

variable [FiniteDimensional ℂ V] {p q : Nat.Partition (finrank ℂ V)}

/-- Conjugate the whole line to any prescribed member of the full special
fibre, including either component of a very even diagram. -/
theorem Family.closure (h : Family o p.parts q.parts) (he : P.ε = if o then 1 else -1) :
    stratum P p ⊆ @closure _ (Zariski.topology (Module.End ℂ V)) (stratum P q) := by
  obtain ⟨W, _, _, _, Q, y, d, he', _, hy, hd, hp, hq⟩ := h
  rintro x ⟨hx, hc⟩
  have hpy : HasColumns y (YoungDiagram.ofPartition p).colLens :=
    fun j ↦ (hp j).trans (residual_parts p j)
  obtain ⟨f, hf, hxy⟩ := (nilpotent_isometry (he'.trans he.symm) hy hx hpy).mpr hc
  have eq : x = f.conj y := by
    ext v
    obtain ⟨v, rfl⟩ := f.surjective v
    simp [hxy]
  let := Zariski.topology (Module.End ℂ V)
  apply mem_closure_iff.mpr
  intro U hu hU
  obtain ⟨g, hg, hne, hsub⟩ := hu x hU
  have hk := Zariski.line_finite (x := x) (v := f.conj d) (z := 0) hg (by simpa using hne)
  obtain ⟨z, hz⟩ := (hk.insert 0).exists_notMem
  have hz' : z ≠ 0 := fun hz' ↦ hz (.inl hz')
  refine ⟨x + z • f.conj d, hsub _ (fun h₀ ↦ hz (.inr h₀)), ?_⟩
  rw [eq, ← map_smul, ← map_add]
  have hyq : HasColumns (y + z • d) (YoungDiagram.ofPartition q).colLens :=
    fun j ↦ (hq z hz' j).trans (residual_parts q j)
  exact ⟨skew_transport (Q.g.add_mem hy (Q.g.smul_mem z hd)) hf, hyq.conj f⟩

end BMSZ.AC.Rows
