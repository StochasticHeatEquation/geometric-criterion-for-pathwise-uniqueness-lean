import Unified.Theory14.StrictTerminal
import Unified.Paths
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Geometric sampling of the actual finite-measure state in Paths.
The closed-set approximation is adapted from the private limit_measure
in Unified.RenewPathsAdapted. The past need not contain ambient null sets. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} [m : MeasurableSpace Ω]
variable {P : Measure Ω} {F : Filtration ℕ m}

variable {b : ℝ}

def whenPast (b : ℝ) (i : ℕ) := (1 - b ^ i).toNNReal

theorem approach (hb : 0 < b) (hu : b < 1) :
    Tendsto (whenPast b) atTop (𝓝[<] (1 : ℝ≥0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hu
    unfold whenPast
    simpa [Function.comp_def] using
      ((continuous_real_toNNReal.tendsto _).comp (h.const_sub 1))
  change (1 - b ^ n).toNNReal < 1
  rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (sub_nonneg.mpr (pow_le_one₀ hb.le hu.le)),
    NNReal.coe_one]
  exact sub_lt_self _ (pow_pos hb n)

def past (G : Filtration ℝ≥0 m) (hb : 0 < b) (hu : b < 1) : Filtration ℕ m :=
  ⟨fun n => G (whenPast b n),fun _ _ h =>
    G.mono (Real.toNNReal_mono (sub_le_sub_left (pow_le_pow_of_le_one hb.le hu.le h) _)),
    fun _ => G.le _⟩

theorem weak_on_subset {S : Set Ω} {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    (hm : ∀ n, Measurable (X n))
    (ht : ∀ ω ∈ S, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    {U : Set (FiniteMeasure ℝ)} (hu : MeasurableSet U) :
    ∃ C : Set Ω, MeasurableSet C ∧ ∀ ω ∈ S, Y ω ∈ U ↔ ω ∈ C := by
  have hbc (f : BoundedContinuousFunction ℝ ℝ≥0) :
      Measurable (fun w : S => ∫⁻ x, (f x : ℝ≥0∞) ∂(Y w.val : Measure ℝ)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun n (w : S) => ∫⁻ x, (f x : ℝ≥0∞) ∂(X n w.val : Measure ℝ)) (fun n => ?_)
        (tendsto_pi_nhds.mpr fun w => ?_)
    · exact (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
        (measurable_subtypeVal.comp ((hm n).comp measurable_subtypeVal))
    · exact ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction f).tendsto _).comp
        (ht w.val w.property)
  have hcl (s : Set ℝ) (hs : IsClosed s) :
      Measurable (fun w : S => (Y w.val : Measure ℝ) s) := by
    have hp (n : ℕ) : (0:ℝ) < 1 / (n+1) := by positivity
    exact measurable_of_tendsto_metrizable (fun n => hbc (thickenedIndicator (hp n) s))
      (tendsto_pi_nhds.mpr fun w => tendsto_lintegral_thickenedIndicator_of_isClosed
        (Y w.val : Measure ℝ) hs (δs := fun n => (1:ℝ)/(n+1)) hp tendsto_one_div_add_atTop_nhds_zero_nat)
  have hm' : Measurable (fun w : S => (Y w.val : Measure ℝ)) :=
    Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed hcl (hcl univ isClosed_univ)
  have my : Measurable (fun w : S => Y w.val) := hm'.subtype_mk
  obtain ⟨C,hC,he⟩ := my hu
  exact ⟨C,hC,fun ω hω => (Set.ext_iff.mp he ⟨ω,hω⟩).symm⟩

variable {G : Filtration ℝ≥0 m} {X : Paths.Process Ω}

theorem state_event (hb : 0 < b) (hu : b < 1) (had : Adapted G X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (he : ∀ᵐ ω ∂P, X 1 ω = Function.leftLim (fun s => X s ω) 1)
    {U : Set (FiniteMeasure ℝ)} (hU : MeasurableSet U) :
    PastVersion P (past G hb hu) (X 1 ⁻¹' U) := by
  let H := past G hb hu
  let S := {ω | Tendsto (fun n => X (whenPast b n) ω) atTop (𝓝 (X 1 ω))}
  have hs : ∀ᵐ ω ∂P, ω ∈ S := by
    filter_upwards [hc,he] with ω hw eq
    change Tendsto _ _ (𝓝 (X 1 ω))
    rw [eq]
    exact (hw.tendsto_nhdsLT_leftLim _).comp (approach hb hu)
  have hm (n) : Measurable[H n] (X (whenPast b n)) := had _
  obtain ⟨C,hC,h⟩ := weak_on_subset (m := ⨆ n, H n) (S := S) (Y := X 1)
    (X := fun n => X (whenPast b n))
    (fun n => (hm n).mono (le_iSup (fun n => H n) n) le_rfl) (fun _ hw => hw) hU
  exact ⟨C,hC,hs.mono fun ω hw => h ω hw⟩

end Unified.Theory14.StrictVisits
