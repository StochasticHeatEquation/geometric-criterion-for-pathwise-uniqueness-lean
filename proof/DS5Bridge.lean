import DS5Limits

/-! Passing from fixed-time bridge densities and conditional backward clock
    estimates to reads on the whole rectangle. No common null set in t or y
    is assumed for heat identities, densities or endpoint limits. -/
noncomputable section
open MeasureTheory Set Filter Topology Unified SheTheorem SHEClosed.Conditional DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {u : Paths.Field Ω}
  {g : Ω → FiniteMeasure ℝ} {γ q K : ℝ}

def Bridge (P : Measure Ω) (Y : Paths.Process Ω) : Prop :=
  ∀ t ∈ timeBox, ∃ V : Ω → ℝ → ℝ≥0, Measurable (Function.uncurry V) ∧
    (∀ᵐ ω ∂P, (Y t ω : Measure ℝ) = Paths.densityMeasure (V ω)) ∧
    ∀ y, ∀ᵐ ω ∂P, Tendsto (fun s => smooth Y t y s ω) (𝓝[<] t) (𝓝 (V ω y : ℝ))

def Clock (P : Measure Ω) (F : Filtration ℝ≥0 m) (g : Ω → FiniteMeasure ℝ)
    (Y : Paths.Process Ω) (γ q K : ℝ) : Prop :=
  ∀ t ∈ timeBox, ∀ y ∈ spaceBox, ∃ (H : ℝ≥0 → Ω → ℝ) (Z : Ω → ℝ), Martingale H F P ∧
    H 0 =ᵐ[P] pole g (t,y) ∧
    (∀ s < t, H s =ᵐ[P] smooth Y t y s) ∧
    (∀ᵐ ω ∂P, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 (H t ω))) ∧
    (∀ᵐ ω ∂P, |H t ω - H 0 ω| ≤ Z ω) ∧
    Integrable (fun ω => (Z ω)^q) P ∧
    ∀ᵐ ω ∂P, P[(fun x => (Z x)^q) | F 0] ω ≤ K * (1+(H 0 ω)^(q*γ))

theorem time_pos {t : ℝ≥0} (ht : t ∈ timeBox) : 0 < t :=
  NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) ht.1)

theorem density_of_bridge (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, IsCadlag (fun s => X s ω)) (he : ∀ᵐ ω ∂P, ∀ s, X s ω = Y s ω)
    (hb : Bridge P Y) (t : ℝ≥0) (ht : t ∈ timeBox) :
    ∀ᵐ ω ∂P, (Y t ω : Measure ℝ) = Paths.densityMeasure (terminal X t ω) := by
  obtain ⟨V,hv,hd,hl⟩ := hb t ht
  have hs : Measurable (fun p : ℝ × Ω => fld (terminal X) (p.2,t,p.1)) :=
    (terminal_meas hm hc).comp (show Measurable (fun p : ℝ × Ω => (p.2,t,p.1)) by fun_prop)
  have h : ∀ᵐ p ∂(volume : Measure ℝ).prod P, fld (terminal X) (p.2,t,p.1) =
      (V p.2 p.1 : ℝ) := by
    have mv : Measurable (fun p : ℝ × Ω => (V p.2 p.1 : ℝ)) :=
      (hv.comp measurable_swap).coe_nnreal_real
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hs mv)).mpr ?_
    filter_upwards with y
    filter_upwards [he,hl y] with ω he' hw
    have a : Tendsto (fun n => slice X (delay n) y (ω,t)) atTop (𝓝 (V ω y : ℝ)) :=
      (hw.comp (sample_tendsto (time_pos ht))).congr'
        ((slice_eventually (time_pos ht) y ω he').mono fun _ h => h.symm)
    rw [fld,terminal,a.liminf_eq,Real.toNNReal_coe]
  have k := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  filter_upwards [k,hd] with ω hk hw
  rw [hw]
  apply withDensity_congr_ae
  filter_upwards [hk] with y hy
  exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (NNReal.coe_injective hy.symm)

omit [IsProbabilityMeasure P] in
theorem reads_of_clock (he : ∀ᵐ ω ∂P, ∀ s, X s ω = Y s ω)
    (hc : Clock P F g Y γ q K) : BackwardReads P F g (terminal X) γ q K := by
  intro t ht y hy
  obtain ⟨H,Z,hm,h0,hb,hl,hz⟩ := hc t ht y hy
  refine ⟨H,Z,hm,h0,?_,hz⟩
  filter_upwards [he,hl,ae_all_iff.mpr (fun n => hb _ (sample_lt (time_pos ht) n))]
    with ω he' hw heq
  have a : Tendsto (fun n => slice X (delay n) y (ω,t)) atTop (𝓝 (H t ω)) := by
    apply (hw.comp (sample_tendsto (time_pos ht))).congr'
    filter_upwards [slice_eventually (time_pos ht) y ω he'] with n hn
    exact (heq n).trans hn.symm
  have hp : 0 ≤ H t ω := ge_of_tendsto a (Eventually.of_forall fun n => HeatStart.nonneg _ _ _)
  rw [terminal,a.liminf_eq,Real.coe_toNNReal _ hp]

theorem ordinary_poles (ma : Adapted F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) (hl : Paths.RepresentsLeft P Y u)
    (hu : Paths.PredictableField F.predictable u)
    (hb : Bridge P Y) (hk : Clock P F g Y γ q K) : PoleReads P F g u γ q K := by
  obtain ⟨X,hm,hd,he⟩ := cadlag_version P Y (fun _ => ma.measurable) hc
  exact bridge_clock ma hc hl hu (terminal_meas hm hd) (density_of_bridge hm hd he hb)
    (reads_of_clock he hk)

#print axioms density_of_bridge
#print axioms reads_of_clock
#print axioms ordinary_poles
end DS5.Box
