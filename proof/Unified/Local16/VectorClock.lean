import Unified.Local16.VectorVersion
import Unified.TailTransfer

/-! Stable noise clock under the short tilt. The integral has an adapted
càdlàg version for the original filtration. The maximal moment constant
is independent of the tilt and the Hilbert space. -/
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

theorem vector_clock
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2))
    (hi : ∀ t, ∀ᵐ ω ∂P, amplitudeClock a (sizeField H) 0 t ω < ∞) (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let X := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z)
      (Vector.thin a (marked H) n)
    let A := amplitudeClock a (sizeField H) 0 T
    let B := 15 * max 1 (C a)
    ∃ L : ℝ≥0 → Ω → E, Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => Q {ω | ∃ t ≤ T, r < ‖X n t ω - L t ω‖}) atTop (𝓝 0) ∧
        Q {ω | ∃ t ≤ T, r < ‖L t ω‖} ≤ B * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (r^a.val)) ∂Q) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size L) T ω)^q ∂Q) ≤
          ENNReal.ofReal (stableConst B.toReal a.val q) * ∫⁻ ω, (A ω)^(q/a.val) ∂Q := by
  intro Q X A B
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  obtain ⟨J,⟨φ,_,hJ⟩,ht⟩ := c.vector_stable D hl hu hb h hi T
  obtain ⟨hp,hg⟩ := marked_pred h
  have hv (n) := c.vector_adapt D hl hu hb (Vector.thin_pred a hp n) T
    (Vector.one_of_dom (Vector.thin_pred a hp n) ((Vector.thin_approx a hp).finite n)
      (fun z => le_abs_self _) T)
  obtain ⟨L,ha,hc,he⟩ := Vector.version (X := fun n => X (φ n)) P
    (fun n => (hv (φ n)).1) (fun n => (hv (φ n)).2) ((c.law_ae D hl hu hb T).mp hJ)
  have hl' : ∀ᵐ ω ∂Q, ∀ t ≤ T, L t ω = J t ω := (c.law_ae D hl hu hb T).mpr he
  have hb' (r : ℝ) (hr : 0 < r) :
      Q {ω | ∃ t ≤ T, r < ‖L t ω‖} ≤ B * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (r^a.val)) ∂Q := by
    refine le_trans (measure_mono_ae ?_) (ht r hr).2
    filter_upwards [hl'] with ω hw
    rintro ⟨t,ht',hgt⟩
    exact ⟨t,ht',by rwa [← hw t ht']⟩
  refine ⟨L,ha,hc,fun r hr => ⟨?_,hb' r hr⟩,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht r hr).1
      (fun _ => zero_le) (fun n => measure_mono_ae ?_)
    filter_upwards [hl'] with ω hw
    rintro ⟨t,ht',hgt⟩
    exact ⟨t,ht',by rwa [← hw t ht']⟩
  · intro q hq hq'
    refine stable_tail hq hq' (peak_meas_cadlag ha hc T) (clock_meas a hg T) ?_
    intro r hr
    have hf : B ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (max_lt ENNReal.one_lt_top (C_lt_top a)).ne
    rw [ENNReal.ofReal_toReal hf]
    refine le_trans (measure_mono ?_) (hb' r hr)
    intro ω hw
    change ENNReal.ofReal r < ⨆ t ≤ T, ‖L t ω‖ₑ at hw
    obtain ⟨t,ht'⟩ := lt_iSup_iff.mp hw
    obtain ⟨ht'',hgt⟩ := lt_iSup_iff.mp ht'
    rw [← ofReal_norm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le] at hgt
    exact ⟨t,ht'',hgt⟩

end Unified.Local16.Control
