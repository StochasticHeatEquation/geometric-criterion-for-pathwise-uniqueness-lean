import BandVectorInt45

/-! Read the original Hilbert jump in the project basis. Canonical
compensation fixes the raw integral against D.N with no coupling. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M L : ℝ} {A : Heat} {c u : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
    {H : ℝ≥0 → Ω → ℝ → Space} {X : ℝ≥0 → Ω → Space}

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb in
theorem scalar_raw45 {g : Ω → ℝ≥0 × ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ}
    (hδ : 0 < δ) (hs : testSquare P S U g)
    (hj : Compensated D (markPart S U (Ioc δ M) g) J) :
    ∀ᵐ ω ∂P, J S ω =
      (∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, p.2.2 * g ω (p.1,p.2.1) ∂D.N ω) -
      ∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, p.2.2 * g ω (p.1,p.2.1) ∂intensity a := by
  have hi := strip_one45 hu hb a hδ M hs
  have hk := ((D.canonical_iff _ _).mp (D.converges_one hj.predictable hi)).compensated
    hj.predictable hi.localCost
  let E := Ioc 0 S ×ˢ U ×ˢ Ioc δ M
  have hm : MeasurableSet E := measurableSet_Ioc.prod (hu.prod measurableSet_Ioc)
  have he : {p : Point | p.1 ≤ S} ∩ E = E :=
    inter_eq_self_of_subset_right fun _ h => h.1.2
  filter_upwards [hj.unique hk] with ω h
  rw [h S]
  let f := fun p : Point => p.2.2 * g ω (p.1,p.2.1)
  change (∫ p in {p : Point | p.1 ≤ S}, E.indicator f p ∂D.N ω) -
    (∫ p in {p : Point | p.1 ≤ S}, E.indicator f p ∂intensity a) = _
  rw [setIntegral_indicator hm,setIntegral_indicator hm,he]

include hu hb in
theorem vector_raw45 (hδ : 0 < δ) (hm : δ ≤ M)
    (hp : Pred F H) (hs : Square P S U H)
    (hx : Jump Conv.basis D H 0 S (bandSet U (Ioc δ M)) X) :
    ∀ᵐ ω ∂P, X S ω =
      (∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, jumpVector45 H ω p ∂D.N ω) -
      ∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, jumpVector45 H ω p ∂intensity a := by
  have hz : Ioc δ M ⊆ Ioi 0 := fun _ e => hδ.trans e.1
  have hi (i : Conv.indices) := scalar_raw45 D hu hb hδ (coord_square Conv.basis hs i)
    (read_jump D Conv.basis hz hx i)
  filter_upwards [ae_all_iff.mpr hi,hs,vector_mem45 D hu hb hδ M hp hs] with ω hw hI hN
  have hI' := (vector_tail45 hu hb a hδ hm (H := H) (ω := ω) hI).1
  apply Conv.basis.repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply,inner_sub_right,← integral_inner hN,← integral_inner hI']
  simp only [jumpVector45,real_inner_smul_right]
  exact hw i

include hu hb in
theorem vector_corrected45 (hδ : 0 < δ) (hm : δ ≤ M)
    (hp : Pred F H) (hs : Square P S U H)
    (hx : Jump Conv.basis D H 0 S (bandSet U (Ioc δ M)) X) :
    ∀ᵐ ω ∂P, X S ω - vectorDrift a S U M H ω =
      (∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M, jumpVector45 H ω p ∂D.N ω) -
      vectorDrift a S U δ H ω := by
  filter_upwards [vector_raw45 D hu hb hδ hm hp hs hx,hs] with ω he hω
  rw [he,(vector_tail45 hu hb a hδ hm (H := H) (ω := ω) hω).2]
  abel

end Unified.Theory11.BandClosure
