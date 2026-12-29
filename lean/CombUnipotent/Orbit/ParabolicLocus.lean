import CombUnipotent.Orbit.ParabolicRegular
import CombUnipotent.Orbit.ParabolicGeometry

/-!
# The H-saturation in JAMS A.5(a)

Use the actual fixed middle fibre. On the regular slice its saturation by
the parabolic stabilizer of N is exactly the locus of sharp ranks. Thus
the relatively open G-orbit intersections are single H-orbits there.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {L : Submodule ℂ V} {X Y : Module.End ℂ (U × V × W)} {l : ℕ}

/-- The saturation of the set in (A.7), inside the fixed real fibre. -/
def RegularLocus (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) (s : Kind) (L : Submodule ℂ V) :=
  {X | X ∈ fibre C D H N ∧ ∃ (A : V →ₗ[ℂ] U) (T : W →ₗ[ℂ] U),
    RealElement H (assemble C D N A T).block ∧
    range (offDiagonal C D A) ≤ L ∧ MaxLeading (orthogonal s) C N A ∧
    RegularForm (!orthogonal s) (D.comp T) (ker (offDiagonal C D A)) ∧
    Over H X (assemble C D N A T).block}

namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N) (hL : Slice C N L)
include Z hs hn

include hL in
theorem regular_locus_iff :
    X ∈ RegularLocus C D H N s L ↔
      X ∈ fibre C D H N ∧ Sharp (orthogonal s) (finrank ℂ U) N X := by
  constructor
  · rintro ⟨hx,A,T,hy,hr,ha,ht,he⟩
    have hh := (Z.transverse_iff hs hn (hL.compl.disjoint.mono_right hr) hy).mpr ⟨ha,ht⟩
    exact ⟨hx,hh.mono fun i ↦ (he.ranks i).symm.le⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    obtain ⟨hx,A,T,rfl⟩ := hx
    obtain ⟨B,R,he,hw,hr,_⟩ := Z.sharp_normal hs hn hx hL h
    have hb := (Z.transverse_iff hs hn (hL.compl.disjoint.mono_right hr) hw.target).mp hw.sharp
    exact ⟨B,R,hw.target,hr,hb.1,hb.2,he⟩

theorem fibre_over_iff (hx : X ∈ fibre C D H N) (hy : Y ∈ fibre C D H N)
    (hr : Sharp (orthogonal s) (finrank ℂ U) N X) :
    Over H X Y ↔ RealOrbit H X Y := by
  obtain ⟨hx,A,T,rfl⟩ := hx
  obtain ⟨hy,B,R,rfl⟩ := hy
  exact Z.sharp_over_iff hs hn hx hy hr

variable (he : N^l = 0) (hk : 0 < finrank ℂ U)
  (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
include he hk hb hL

theorem locus_dense : Euclidean.DenseIn (fibre C D H N) (RegularLocus C D H N s L) := by
  obtain ⟨R,hr,ht⟩ := Z.fibre_exists hs hn he hk hb
  have hc := (Z.fibre_shape hs hn (hn.read_columns he) hr).mp ht
  have hd : Euclidean.DenseIn (fibre C D H N)
      {Y | Y ∈ fibre C D H N ∧ ∀ i, powerRank R i ≤ powerRank Y i} :=
    Euclidean.dense_ranks hc.nilpotent (fun Y hy ↦ ⟨R,fun _ ↦ le_rfl,fibre_line hy hr⟩)
  have h : RegularLocus C D H N s L =
      {Y | Y ∈ fibre C D H N ∧ ∀ i, powerRank R i ≤ powerRank Y i} := by
    ext Y
    rw [Z.regular_locus_iff hs hn hL,Set.mem_ofPred_eq]
    apply and_congr_right
    intro hy
    exact ⟨fun h i ↦ ((hc i).trans (((Z.fibre_shape hs hn (hn.read_columns he) hy).mp h) i).symm).le,
      ht.mono⟩
  rwa [h]

theorem locus_orbit_open (hx : X ∈ RegularLocus C D H N s L) :
    Euclidean.OpenIn (fibre C D H N) {Y | Y ∈ fibre C D H N ∧ Over H X Y} := by
  obtain ⟨hf,hr⟩ := (Z.regular_locus_iff hs hn hL).mp hx
  have heq : family C D H {N} = fibre C D H N := by
    ext Y
    simp [family]
  have ho : OpenOrbit H X (family C D H {N}) := by
    rw [Z.family_open_iff hs hn he (fun n h ↦ by rw [Set.mem_singleton_iff.mp h]; exact .refl _ _)
      (hn.read_columns he) hk hb]
    exact ⟨⟨X,by rwa [heq],.refl _ _⟩,(Z.fibre_shape hs hn (hn.read_columns he) hf).mp hr⟩
  have h : {Y | Y ∈ fibre C D H N ∧ Over H X Y} =
      {Y | Y ∈ fibre C D H N ∧ RealOrbit H X Y} := by
    ext Y
    exact and_congr_right fun hy ↦ Z.fibre_over_iff hs hn hf hy hr
  rw [h,← heq]
  exact ho.2

theorem prop_A_5_a :
    Euclidean.OpenIn (fibre C D H N) (RegularLocus C D H N s L) ∧
    Euclidean.DenseIn (fibre C D H N) (RegularLocus C D H N s L) ∧
    ∀ X ∈ RegularLocus C D H N s L,
      Euclidean.OpenIn (fibre C D H N) {Y | Y ∈ fibre C D H N ∧ Over H X Y} := by
  refine ⟨Euclidean.openIn_of_near (fun _ h ↦ h.1) ?_,Z.locus_dense hs hn hL he hk hb,
    fun _ ↦ Z.locus_orbit_open hs hn hL he hk hb⟩
  intro X hx
  obtain ⟨hf,hr⟩ := (Z.regular_locus_iff hs hn hL).mp hx
  have hc := (Z.fibre_shape hs hn (hn.read_columns he) hf).mp hr
  exact (Euclidean.ranks_near hc.nilpotent).mono fun Y hy hf' ↦
    (Z.regular_locus_iff hs hn hL).mpr ⟨hf',hr.mono hy⟩

end WittData
end BMSZ.Orbit.Parabolic
