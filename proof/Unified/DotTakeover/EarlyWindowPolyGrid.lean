import Unified.DotTakeover.EarlyWindowPolyStopGlue
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindowPoly
open Unified.DotTakeover.EarlyWindow
universe u
open SHEUnified.G20Exact.Entropy (Time H terminal)
open Unified.DotTakeover.SampleUpper (bracket paperReadEarly paper_four_q paper_mesh_small)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage)
open G23.JointLaw (path path_meas path_agrees Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit_pos sampling_ratio_data)
open Unified.Local16.Bias
attribute [local instance] SampleLaw.m SampleLaw.pProb SampleLaw.qProb SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1400000

/-- Original Gaussian early-window conclusion on the exact actual
sample grid with canonical B106 transition laws and V20 stopped entropy.
Only the original uniform-in-start ordinary-window output and original
mass-change eligibility remain interfaces. -/
theorem white_actual_early_grid {γ σ COrd G H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible 2 γ) (hσ : 0<σ) (hσ1 : σ<1) (hCOrd : 0≤COrd)
    (hG0 : 0<G) (hH0 : 1≤H0) (hc0 : 0<c0) (hC0 : 0<C0)
    {Ωn : ℕ→Type u} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ→FM} {Bn : ℕ→Strong.Fixed 2} {dn kn : ℕ→ℝ}
    {Wn : ∀ n, WhiteNoise (Pn n) (Fn n)}
    (hX : ∀ n, SchemePath (ClockRoot.Driver.white (Wn n)) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (ClockRoot.Driver.white (Wn n)) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (ho : ∀ n, ∀ᵐ w ∂Pn n, ∀ t, (Yn n t w : Measure ℝ) ≤ (Xn n t w : Measure ℝ))
    (hd : ∀ n, 0<dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hk : Tendsto kn atTop atTop)
    (hG : ∀ n, (∫ w, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 w))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)<G)
    (hEligible : ∀ n, ∀ᵐ l : ℝ ∂volume, 0<l →
      DotBias6.Eligible (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (ratio (Xn n) (Yn n) (dn n)) 2 2 l)
    (K : ℕ→ℝ≥0→Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (ClockRoot.Driver.white (Wn n)) (Bn n) γ (K n))
    (D0 : ℝ≥0) (hD0 : 4≤D0) (b : ℝ)
    (hOrd : ∀ᶠ i : ℕ in atTop, let g := PaperGrid.mk 0 i D0 b
      ∀ v : ℝ≥0, (g.q:ℝ)≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM,
          ordinaryRealAverage g.q (Unified.Local16.Window05.k 2 γ) (c0*heatKernel 1 1)
            (max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1)) (actualTerminalProb (K n) (hK n) v μ)) atTop ≤
          COrd*((g.q:ℝ)/((g.q:ℝ)+(v:ℝ)))^σ) :
    ∃ CE : ℝ, 0≤CE ∧ ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, let g := PaperGrid.mk 0 i D0 b
      bracket (paperReadEarly (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) (Yn n) g 2 γ H0 c0 C0) ≤
        CE*(1+G)*(g.q:ℝ)^σ+e n := by
  let Z := fun n => ratio (Xn n) (Yn n) (dn n)
  have data (n : ℕ) := sampling_ratio_data (hX n) (hY n) (ho n) (hd n) (hdeq n)
  have dy (n : ℕ) := (Unified.Local16.Window05.original_inputs (hY n)).2.2
  have hstop (n : ℕ) := DotBias6.choose_stop (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      ha.lower hG0 (hG n) (hEligible n)
  choose θ hθs hθt hθent hθrisk using hstop
  let S := fun n => actualStoppedSampleLaw (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
    (hθs n) (hθt n) (hθent n)
  have hprice := DotBias6.price_pos (show 0<Real.log 2/2 by positivity)
  let B0 := DotBias6.lowConstant 2
  have hB0 : 0≤B0 := by unfold B0 DotBias6.lowConstant; have := ha.lower; positivity
  have hEnt : ∀ n, H (S n).P ((S n).D terminal)≤B0*(1+G) := fun n =>
    (actual_stopped_sample_bound (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      (hθs n) (hθt n) (hθent n)).trans (DotBias6.low_constants ha.lower hG0).1
  let e := fun n => DotBias6.remainder G (kn n)
  have he : ∀ n, 0≤e n := by
    intro n
    unfold e DotBias6.remainder
    split
    · rename_i h; have : 0<kn n := by linarith
      positivity
    · norm_num
  have he0 : Tendsto e atTop (𝓝 0) := DotBias6.remainder_tendsto hk G
  have hTV : ∀ n A, MeasurableSet A → (S n).Q.real A ≤ (S n).Qs.real A+e n := fun n =>
    actual_stopped_sample_tv (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      (hθs n) (hθt n) (hθent n) (hθrisk n)
  have hAct : ∀ n, WhiteSampleActual (S n) (Bn n) γ := by
    intro n
    refine ⟨Fn n,(show (Fn n).IsComplete (Pn n) from inferInstance),(show (Fn n).IsRightContinuous from inferInstance),Wn n,Yn n,wn n,νn n,hY n,rfl,?_⟩
    exact (path_agrees (dy n)).mono fun w hw t => hw t.val.toNNReal
  have hFam (n : ℕ) := Strong.white_graph_family (Bn n) ha
  choose Q hQ huQ hGraph hKer using hFam
  have hMap (n : ℕ) (v : ℝ≥0) (μ : FM) : ClosedWindow.terminal v (Q n μ) = actualTerminalProb (K n) (hK n) v μ := by
    apply ProbabilityMeasure.toMeasure_injective
    obtain ⟨X,z,hsol,hm⟩ := hK n μ
    rw [ClosedWindow.white_any_ambient ha (huQ n) hsol v,ProbabilityMeasure.toMeasure_map]
    exact hm v
  obtain ⟨CE,hCE,hEarly⟩ := white_early_window_actual_sequence ha hσ hσ1 hCOrd hB0 hG0.le
  refine ⟨CE,hCE,?_⟩
  filter_upwards [eventually_ge_atTop 2,hOrd] with i hi hord
  let g := PaperGrid.mk 0 i D0 b
  have hu : 0<(g.q:ℝ) := NNReal.coe_pos.mpr (samplingUnit_pos i hD0)
  have h4 := paper_four_q g hD0
  have hh := paper_mesh_small g hi
  have hor' : ∀ v : ℝ≥0, (g.q:ℝ)≤(v:ℝ) → (v:ℝ)≤1/2 →
      limsup (fun n => ⨆ μ : FM, ordinaryRealAverage g.q (Unified.Local16.Window05.k 2 γ)
        (c0*heatKernel 1 1) (max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1))
        (ClosedWindow.terminal v (Q n μ))) atTop ≤ COrd*((g.q:ℝ)/((g.q:ℝ)+(v:ℝ)))^σ := by
    intro v hv hV
    simp only [hMap]
    exact hord v hv hV
  have hres := hEarly (meshSize i) g.q H0 c0 C0 hu (by linarith) hh hH0 hc0 hC0
    S Bn Q e he he0 hEnt hTV hKer huQ hAct hor'
  refine ⟨e,he0,?_⟩
  filter_upwards [hres] with n h
  rw [actual_stopped_bracket_eq (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      (hθs n) (hθt n) (hθent n) g hi hD0 H0 c0 C0] at h
  exact h

/-- Original marked stable early-window conclusion on the exact actual
sample grid with canonical B106 transition laws and V20 stopped entropy.
Only the original uniform-in-start ordinary-window output and original
mass-change eligibility remain interfaces. -/
theorem marked_actual_early_grid (δ : Stable.Index) {γ σ COrd G H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hσ : 0<σ) (hσ1 : σ<1) (hCOrd : 0≤COrd)
    (hG0 : 0<G) (hH0 : 1≤H0) (hc0 : 0<c0) (hC0 : 0<C0)
    {Ωn : ℕ→Type u} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ→FM} {Bn : ℕ→Strong.Fixed δ.val} {dn kn : ℕ→ℝ}
    {Dn : ∀ n, Stable.MarkedPRM δ (Pn n) (Fn n)}
    (hX : ∀ n, SchemePath (ClockRoot.Driver.marked (Dn n)) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (ClockRoot.Driver.marked (Dn n)) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (ho : ∀ n, ∀ᵐ w ∂Pn n, ∀ t, (Yn n t w : Measure ℝ) ≤ (Xn n t w : Measure ℝ))
    (hd : ∀ n, 0<dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hk : Tendsto kn atTop atTop)
    (hG : ∀ n, (∫ w, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 w))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)<G)
    (hEligible : ∀ n, ∀ᵐ l : ℝ ∂volume, 0<l →
      DotBias6.Eligible (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (ratio (Xn n) (Yn n) (dn n)) 2 δ.val l)
    (K : ℕ→ℝ≥0→Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (ClockRoot.Driver.marked (Dn n)) (Bn n) γ (K n))
    (D0 : ℝ≥0) (hD0 : 4≤D0) (b : ℝ)
    (hOrd : ∀ᶠ i : ℕ in atTop, let g := PaperGrid.mk 0 i D0 b
      ∀ v : ℝ≥0, (g.q:ℝ)≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM,
          ordinaryRealAverage g.q (Unified.Local16.Window05.k δ.val γ) (c0*heatKernel 1 1)
            (max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1)) (actualTerminalProb (K n) (hK n) v μ)) atTop ≤
          COrd*((g.q:ℝ)/((g.q:ℝ)+(v:ℝ)))^σ) :
    ∃ CE : ℝ, 0≤CE ∧ ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, let g := PaperGrid.mk 0 i D0 b
      bracket (paperReadEarly (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) (Yn n) g δ.val γ H0 c0 C0) ≤
        CE*(1+G)*(g.q:ℝ)^σ+e n := by
  let Z := fun n => ratio (Xn n) (Yn n) (dn n)
  have data (n : ℕ) := sampling_ratio_data (hX n) (hY n) (ho n) (hd n) (hdeq n)
  have dy (n : ℕ) := (Unified.Local16.Window05.original_inputs (hY n)).2.2
  have hstop (n : ℕ) := DotBias6.choose_stop (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      ha.lower hG0 (hG n) (hEligible n)
  choose θ hθs hθt hθent hθrisk using hstop
  let S := fun n => actualStoppedSampleLaw (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
    (hθs n) (hθt n) (hθent n)
  have hprice := DotBias6.price_pos (show 0<Real.log 2/2 by positivity)
  let B0 := DotBias6.lowConstant δ.val
  have hB0 : 0≤B0 := by unfold B0 DotBias6.lowConstant; have := ha.lower; positivity
  have hEnt : ∀ n, H (S n).P ((S n).D terminal)≤B0*(1+G) := fun n =>
    (actual_stopped_sample_bound (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      (hθs n) (hθt n) (hθent n)).trans (DotBias6.low_constants ha.lower hG0).1
  let e := fun n => DotBias6.remainder G (kn n)
  have he : ∀ n, 0≤e n := by
    intro n
    unfold e DotBias6.remainder
    split
    · rename_i h; have : 0<kn n := by linarith
      positivity
    · norm_num
  have he0 : Tendsto e atTop (𝓝 0) := DotBias6.remainder_tendsto hk G
  have hTV : ∀ n A, MeasurableSet A → (S n).Q.real A ≤ (S n).Qs.real A+e n := fun n =>
    actual_stopped_sample_tv (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      (hθs n) (hθt n) (hθent n) (hθrisk n)
  have hAct : ∀ n, MarkedSampleActual δ (S n) (Bn n) γ := by
    intro n
    refine ⟨Fn n,(show (Fn n).IsComplete (Pn n) from inferInstance),(show (Fn n).IsRightContinuous from inferInstance),Dn n,Yn n,wn n,νn n,hY n,rfl,?_⟩
    exact (path_agrees (dy n)).mono fun w hw t => hw t.val.toNNReal
  have hFam (n : ℕ) := Strong.marked_graph_family δ (Bn n) ha
  choose Q hQ huQ hGraph hKer using hFam
  have hMap (n : ℕ) (v : ℝ≥0) (μ : FM) : ClosedWindow.terminal v (Q n μ) = actualTerminalProb (K n) (hK n) v μ := by
    apply ProbabilityMeasure.toMeasure_injective
    obtain ⟨X,z,hsol,hm⟩ := hK n μ
    rw [ClosedWindow.marked_any_ambient ha (huQ n) hsol v,ProbabilityMeasure.toMeasure_map]
    exact hm v
  obtain ⟨CE,hCE,hEarly⟩ := marked_early_window_actual_sequence δ ha hσ hσ1 hCOrd hB0 hG0.le
  refine ⟨CE,hCE,?_⟩
  filter_upwards [eventually_ge_atTop 2,hOrd] with i hi hord
  let g := PaperGrid.mk 0 i D0 b
  have hu : 0<(g.q:ℝ) := NNReal.coe_pos.mpr (samplingUnit_pos i hD0)
  have h4 := paper_four_q g hD0
  have hh := paper_mesh_small g hi
  have hor' : ∀ v : ℝ≥0, (g.q:ℝ)≤(v:ℝ) → (v:ℝ)≤1/2 →
      limsup (fun n => ⨆ μ : FM, ordinaryRealAverage g.q (Unified.Local16.Window05.k δ.val γ)
        (c0*heatKernel 1 1) (max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1))
        (ClosedWindow.terminal v (Q n μ))) atTop ≤ COrd*((g.q:ℝ)/((g.q:ℝ)+(v:ℝ)))^σ := by
    intro v hv hV
    simp only [hMap]
    exact hord v hv hV
  have hres := hEarly (meshSize i) g.q H0 c0 C0 hu (by linarith) hh hH0 hc0 hC0
    S Bn Q e he he0 hEnt hTV hKer huQ hAct hor'
  refine ⟨e,he0,?_⟩
  filter_upwards [hres] with n h
  rw [actual_stopped_bracket_eq (dy n) (data n).1 (data n).2.1 (data n).2.2.1 (data n).2.2.2
      (hθs n) (hθt n) (hθent n) g hi hD0 H0 c0 C0] at h
  exact h

end Unified.DotTakeover.EarlyWindowPoly
#print axioms Unified.DotTakeover.EarlyWindowPoly.white_actual_early_grid
#print axioms Unified.DotTakeover.EarlyWindowPoly.marked_actual_early_grid

