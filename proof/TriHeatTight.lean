import TriHeatProject

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Conditional (outside)
open SHEClosed.Actual.PathSpace (path path_meas ProductLp Space consistent_closed)
open SHEClosed.Actual.Limit (represents)

variable {V : ℕ → Paths.Field Ω}

theorem triangular_clock_tail (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    (T : ℕ) :
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, Energy P T (V i) + Root P T a (amp h (i+1) u (V i)) ≤ C) ∧
    Tendsto (fun r => ⨆ i, ∫⁻ ω, partRoot T a (amp h (i+1) u (V i)) (outside r) ω ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun r => ⨆ i, ∫⁻ ω, ∫⁻ z in outside r,
      ClockRoot.read (V i) ω z ∂Clock.spaceTime T ∂P) atTop (𝓝 0) := by
  choose J j using fun i => (q i).solves T
  refine ⟨⟨ceiling T a γ μ ν,ceiling_fin h T μ ν,fun i =>
    (add_le_add le_add_self le_rfl).trans
      (uniform_energy s (Nat.succ_pos i) (q i).predictable (j i))⟩,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tail_zero h T μ ν) (fun _ => bot_le) (fun r => iSup_le fun i =>
        tail_bound s (Nat.succ_pos i) (q i).predictable (j i) r)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (one_tail T ν)
    (fun _ => bot_le) (fun r => iSup_le fun i =>
      (mean_restricted (q i).predictable ((q i).mean (Group02.RegDensity.pred s)
        (Nat.succ_pos i) T) (outside r)).le)

theorem tight_L1 (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V) (T : ℕ) :
    TightRV (fun _ : ℕ => P) (fun i => Y T (V i)) := by
  apply tight_approx
  intro δ hd ε hε
  have hd' := ENNReal.ofReal_pos.mpr hd
  obtain ⟨r,hr⟩ := (ENNReal.tendsto_nhds_zero.mp (one_tail T ν) _
    (ENNReal.mul_pos hε.ne' hd'.ne')).exists
  refine ⟨_,(tight_H s q T).image (cut T r).continuous,fun i => ?_⟩
  have hu := Group02.RegDensity.pred s
  have hv := (q i).predictable
  have hm : Measurable (SHEClosed.Conditional.mass ((Clock.spaceTime T).restrict (outside r))
      (SHEClosed.Actual.Tight.V (V i))) := (V_meas hv).lintegral_prod_right
  have he := mean_restricted hv ((q i).mean hu (Nat.succ_pos i) T) (outside r)
  have hn : (∫⁻ ω, SHEClosed.Conditional.mass ((Clock.spaceTime T).restrict (outside r))
      (SHEClosed.Actual.Tight.V (V i)) ω ∂P) ≤ ε * ENNReal.ofReal δ := by
    simpa only [SHEClosed.Conditional.mass,SHEClosed.Actual.Tight.V,
      SHEClosed.Actual.PathSpace.value,SHEClosed.Actual.Limit.slices,
      ENNReal.ofReal_coe_nnreal,ClockRoot.read,heatTail,heat] using (he.le.trans hr)
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div hm.aemeasurable hd'.ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hd'.ne' ENNReal.ofReal_ne_top).mpr hn))
  filter_upwards [cut_error T hv ((q i).represented hu (Nat.succ_pos i)) r] with ω hw
  intro he'
  rw [← hw,← ofReal_norm,← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (le_of_lt he')

theorem triangular_projection_compactness (s : SchemePath d .power γ μ Z u)
    (q : Approx b h ν u V) :
    TightRV (fun _ : ℕ => P) (fun i => path (V i)) := by
  have ht : TightRV (fun _ : ℕ => P) (fun i ω => ((path (V i) ω).val : ProductLp)) :=
    tight_countable (fun T => (tight_L1 s q T).pair (tight_H s q T))
  intro ε hε
  obtain ⟨K,hK,hm⟩ := ht ε hε
  have hi : IsCompact ((fun e : Space => e.val) ⁻¹' K) :=
    consistent_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  exact ⟨_,hi,hm⟩

structure Conclusion (P : Measure Ω) (ν : FiniteMeasure ℝ) (V : ℕ → Paths.Field Ω) : Prop where
  mean : ∀ i T, Mean P T ν (V i)
  paths : ∀ i, represents P SHEClosed.Actual.PathSpace.read (path (V i)) (V i)
  measurable : ∀ i, Measurable (path (V i))
  tight : TightRV (fun _ : ℕ => P) (fun i => path (V i))
  laws : IsTightMeasureSet (range (fun i => P.map (path (V i))))

theorem tight_from_lower (s : SchemePath d .power γ μ Z u)
    (q : Approx b h ν u V) : Conclusion P ν V := by
  have hu := Group02.RegDensity.pred s
  have hr i := (q i).represented hu (Nat.succ_pos i)
  have hm i := path_meas (q i).predictable (hr i)
  have ht := triangular_projection_compactness s q
  exact ⟨fun i => (q i).mean hu (Nat.succ_pos i),hr,hm,ht,
    laws_of_tight (Ω:=fun _ => Ω) (P:=fun _ => P) V hm ht⟩

theorem white_tight_from_lower {W B : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u)
    (q : Approx (.white B) ⟨by norm_num,le_rfl,s.admissible.1,s.admissible.2⟩ ν u V) :
    Conclusion P ν V :=
  tight_from_lower (white_lower s) q

theorem marked_tight_from_lower {δ : Stable.Index} {D B : Stable.MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u)
    (q : Approx (.marked B) ⟨δ.property.1,δ.property.2.le,s.admissible.1,s.admissible.2⟩ ν u V) :
    Conclusion P ν V :=
  tight_from_lower (marked_lower s) q

end SHEUnified.TriHeat
end
