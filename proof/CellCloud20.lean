import Unified.Theory14.SourceSlice
import CellRawReference20
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open Unified.Theory11 Unified.Theory14.Source
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc
variable {α : Unified.Stable.Index} {D : Finset ℤ}

@[instance_reducible] def cutSigma (A : Set Point) : MeasurableSpace Cloud :=
  MeasurableSpace.comap (slice A) inferInstance

lemma mass_known {A B : Set Point} (hm : MeasurableSet A) (hs : A ⊆ B) :
    Measurable[cutSigma B] (fun ω => rain ω A) := by
  have e : (fun ω => rain ω A) = (fun ν : Measure Point => ν A) ∘ slice B := by
    funext ω
    simp only [Function.comp_apply,slice,Measure.restrict_apply hm,inter_eq_self_of_subset_left hs]
  rw [e]
  exact (Measure.measurable_coe hm).comp (Measurable.of_comap_le le_rfl)

def rainHistory : Filtration ℝ≥0 (inferInstance : MeasurableSpace Cloud) where
  seq t := cutSigma {p | p.1 ≤ t}
  mono' := by
    intro s t hst
    apply Measurable.comap_le
    apply Measure.measurable_of_measurable_coe
    intro A ha
    simp_rw [slice,Measure.restrict_apply ha]
    exact mass_known (ha.inter (measurableSet_le measurable_fst measurable_const))
      (fun _ hp => le_trans hp.2 hst)
  le' _ := (slice_meas _ (measurableSet_le measurable_fst measurable_const)).comap_le

def patch (A : Window α) : Patch (intensity α) := ⟨A.carrier,A.measurable,A.finite⟩

lemma count_known {A : Window α} {B : Set Point} (hs : A.carrier ⊆ B) :
    Measurable[cutSigma B] (tally (patch A)) :=
  hit_embedding.measurable_invFun.comp (mass_known A.measurable hs)

/-- A fixed raw sample space for every index. The spatial position of
each atom is present in rain and never reconstructed from a cell path. -/
def rainPRM (α : Unified.Stable.Index) :
    MarkedPRM α (cloudLaw (intensity α)) rainHistory where
  N := rain
  eval := rain_meas
  count A := tally (patch A)
  measurable A := tally_meas (patch A)
  version A := tally_version (patch A)
  law A := tally_law (patch A)
  disjoint _ A h := tally_independent (fun i => patch (A i)) h
  past _ _ h := count_known (fun p hp => h p hp)
  future t := by
    have h := slice_independent (intensity α)
      (B := {p : Point | p.1 ≤ t}) (C := {p : Point | t < p.1})
      (measurableSet_le measurable_fst measurable_const)
      (measurableSet_lt measurable_const measurable_fst)
      (disjoint_left.mpr fun p h g => (show p.1 ≤ t from h).not_gt g)
    exact indep_of_indep_of_le h le_rfl (iSup_le fun A =>
      (count_known (A := A.val) (B := {p : Point | t < p.1}) (fun p hp => A.property p hp)).comap_le)

universe u
variable {A : Type u} [mA : MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
  {G : Filtration ℝ≥0 mA} {U : A → Cells D} {L : Model D}
  {σ : A → WithTop ℝ≥0} {b : A → State D}

/-- Common stable cell noise in the finite-dimensional law sense.
This condition involves only the input distribution, the fixed intensity,
and the unscaled integral on each geometric cell. -/
def StableCellLaw (α : Unified.Stable.Index) (L : Model D) (μ : Measure A) (U : A → Cells D) :=
  ∀ W, Reference L (rainPRM α) W → FiniteLaws μ U (cloudLaw (intensity α)) W

omit [IsProbabilityMeasure μ] in
theorem law_iff_one_reference {W} (h : Reference L (rainPRM α) W) :
    StableCellLaw α L μ U ↔ FiniteLaws μ U (cloudLaw (intensity α)) W := by
  refine ⟨fun hs => hs W h,?_⟩
  intro hs V hv J
  refine (hs J).trans (Measure.map_congr ?_)
  filter_upwards [reference_unique h hv] with ω he
  rw [he]

abbrev FixedCalculus (α : Unified.Stable.Index) (L : Model D) :=
  Calculus (mΞ := ambient (cloudLaw (intensity α))) (selector L) (usualPRM (rainPRM α))

/-- The stable law condition is non-vacuous, and is independent of the
particular version used for the integral on the fixed cloud. -/
theorem fixed_reference (hc : FixedCalculus α L) : ∃ W, Reference L (rainPRM α) W :=
  reference_exists L (rainPRM α) hc

theorem solve_stable {f : Read D} (mf : Measurable f) (cf : Causal f)
    (marked : MarkedAPI.{u} α L f) (hc : FixedCalculus α L)
    (hz : CellAdapted G U) (cz : ∀ᵐ ω ∂μ, ∀ i, IsCadlag (U ω i))
    (hi : independentFuture μ G U) (hlaw : StableCellLaw α L μ U)
    (hs : IsStoppingTime G σ) (hf : ∀ᵐ ω ∂μ, σ ω ≠ ⊤) (hb : Measurable[hs.measurableSpace] b) :
    OriginalStrong α L μ G U σ b f := by
  have : StandardBorelSpace Cloud := cloud_standard
  obtain ⟨W,hw⟩ := fixed_reference hc
  have h := law_of_finite hz.full hw.adapted.full (hlaw W hw)
  exact solve_from_law mf cf marked hz cz hi (visiblePRM (rainPRM α)) hw.adapted
    (hw.cadlag.mono fun _ e i => (e i).isRightContinuous) hw.integral h hs hf hb

#check rainPRM
#print axioms rainPRM
#check law_iff_one_reference
#print axioms law_iff_one_reference
#check fixed_reference
#print axioms fixed_reference
#check solve_stable
#print axioms solve_stable
end SHEUnified.G20Desc
end
