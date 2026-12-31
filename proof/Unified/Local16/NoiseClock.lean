import Unified.Local16.VectorClock

/-! Finite-horizon version of the tilted jump noise bound at the exact
candidate clock. The field need have no moment control after T. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω → ℝ≥0 → ℝ → E}
open Unified.BridgeScale Unified.Tail

def noiseClock (a : Index) (H : Ω → ℝ≥0 → ℝ → E) (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ s in Ioc 0 T, ∫⁻ y, ‖H ω s y‖ₑ ^ a.val ∂volume ∂timeMeasure

theorem tilted_noise_clock
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2)) (T : ℝ≥0)
    (hi : ∀ᵐ ω ∂c.law D hl hu hb T, noiseClock a H T ω < ∞) :
    let Q := c.law D hl hu hb T
    let X := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z)
      (Vector.thin a (marked H) n)
    let A := noiseClock a H T
    let B := 15 * max 1 (C a)
    ∃ L : ℝ≥0 → Ω → E, Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => Q {ω | ∃ t ≤ T, r < ‖X n t ω - L t ω‖}) atTop (𝓝 0) ∧
        Q {ω | ∃ t ≤ T, r < ‖L t ω‖} ≤ B * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (r^a.val)) ∂Q) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size L) T ω)^q ∂Q) ≤
          ENNReal.ofReal (stableConst B.toReal a.val q) * ∫⁻ ω, (A ω)^(q/a.val) ∂Q := by
  intro Q X A B
  let K := fun ω s y => if s ≤ T then H ω s y else 0
  have hk : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => K p.1.2 p.1.1 p.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F := F)
    exact Measurable.ite (measurableSet_le (ht.comp measurable_fst) measurable_const)
      h measurable_const
  have hA (r ω) : amplitudeClock a (sizeField K) 0 r ω = noiseClock a H (min r T) ω := by
    have he : Ioc 0 (min r T) = Iic T ∩ Ioc 0 r := by
      ext s
      simp only [mem_Ioc,mem_inter_iff,mem_Iic,le_min_iff]
      tauto
    unfold amplitudeClock noiseClock
    rw [he,← Measure.restrict_restrict measurableSet_Iic,← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ≤ T
    · simp [sizeField,K,hs]
    · simp [sizeField,K,hs,ENNReal.zero_rpow_of_pos (zero_lt_one.trans a.property.1)]
  have hc (r) : ∀ᵐ ω ∂P, amplitudeClock a (sizeField K) 0 r ω < ∞ := by
    filter_upwards [(c.law_ae D hl hu hb T).mp hi] with ω hw
    rw [hA]
    exact (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right r T))).trans_lt hw
  obtain ⟨L,ha,hcad,ht,hq⟩ := c.vector_clock D hl hu hb hk hc T
  have he : amplitudeClock a (sizeField K) 0 T = A := funext fun ω => by
    rw [hA,min_self]
  rw [he] at ht hq
  refine ⟨L,ha,hcad,fun r hr => ⟨?_,(ht r hr).2⟩,hq⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht r hr).1
    (fun _ => zero_le) (fun n => measure_mono ?_)
  rintro ω ⟨t,ht',hgt⟩
  refine ⟨t,ht',?_⟩
  have hf (p : Point) (hp : p ∈ before t) :
      Vector.thin a (marked K) n (ω,p) = Vector.thin a (marked H) n (ω,p) := by
    have hs := (show p.1 ≤ t from hp).trans ht'
    have he : marked K (ω,p) = marked H (ω,p) := by simp [marked,K,hs]
    by_cases hmem : p ∈ (exhaustion a n).carrier ∧ ‖marked H (ω,p)‖ ≤ (n:ℝ)
    · have hmem' : p ∈ (exhaustion a n).carrier ∧ ‖marked K (ω,p)‖ ≤ (n:ℝ) := by rwa [he]
      exact (indicator_of_mem hmem' (marked K)).trans
        (he.trans (indicator_of_mem hmem (marked H)).symm)
    · have hmem' : ¬ (p ∈ (exhaustion a n).carrier ∧ ‖marked K (ω,p)‖ ≤ (n:ℝ)) := by rwa [he]
      exact (indicator_of_notMem hmem' (marked K)).trans
        (indicator_of_notMem hmem (marked H)).symm
  simp only [Vector.compensated]
  rw [setIntegral_congr_fun (before_meas t) hf,
    setIntegral_congr_fun (before_meas t)
      (fun p hp => congrArg ((1+c.field l u (ω,p)) • ·) (hf p hp))]
  exact hgt

end Unified.Local16.Control
