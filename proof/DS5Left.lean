import DS5Peak

/-! Identify the density of the left measure itself. No fixed-time
    continuity of a jump solution or density at every time is required. -/
noncomputable section
open MeasureTheory Set Filter Topology Unified SheTheorem SHEClosed.Actual DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Peak
set_option maxHeartbeats 480000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Y X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {H : ℝ≥0 → Ω → ℝ} {γ q K y : ℝ} {t : ℝ≥0}

theorem along (ht : 0 < t) (hb : ∀ s < t, H s =ᵐ[P] back Y t y s)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 (H t ω))) :
    (fun ω => (profile Y ht y ω : ℝ)) =ᵐ[P] H t := by
  obtain ⟨hs,hs'⟩ := (approach ht).choose_spec
  filter_upwards [hl,ae_all_iff.mpr fun n => hb _ (hs n)] with ω hw he
  have h : Tendsto (fun n => back Y t y ((approach ht).choose n) ω) atTop (𝓝 (H t ω)) :=
    (hw.comp hs').congr (fun n => he n)
  have hn : 0 ≤ H t ω := ge_of_tendsto h (Eventually.of_forall fun _ => HeatStart.nonneg _ _ _)
  rw [profile,h.liminf_eq,Real.coe_toNNReal _ hn]

theorem result (h : Maximal P F μ Y γ q K) (hq : 1 ≤ q) (hk : 0 ≤ K)
    (ht : t ∈ timeBox) (y : ℝ) :
    TerminalResult P Y μ (time_pos ht) y 0 γ {q} (fun _ => (2*K)^(1/q:ℝ)) := by
  obtain ⟨H,Z,hm,h0,hb,hl,hz,hi,hk'⟩ := h t ht y
  have e := along (time_pos ht) hb hl
  refine ⟨(hm.integrable _).congr e.symm,?_,
    fun s hs => (hm.integrable _).congr (hb _ hs),?_,?_⟩
  · rw [integral_congr_ae e,expectation hm h0]
  · refine (left_L1 hm hq hl hz hi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply lintegral_congr_ae
    filter_upwards [hb s hs,e] with ω hw hw' using by rw [hw,hw']
  · intro r hr
    have eq : r = q := hr
    subst r
    have a := moment hm hq hk (HeatStart.nonneg μ t y) h0
      (hz.mono fun _ hw => hw t le_rfl) hi hk'
    have v : (fun ω => (profile Y (time_pos ht) y ω : ℝ) - HeatStart.evolve μ t y) =ᵐ[P]
        (fun ω => H t ω - HeatStart.evolve μ t y) := e.sub (EventuallyEq.refl _ _)
    rw [eLpNorm_congr_ae v,zero_mul,Real.rpow_zero,one_mul]
    exact a

def left (Y : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) :=
  Function.leftLim (fun s => Y s ω) t

theorem profile_left (ma : Adapted F Y) (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω))
    (h : Maximal P F μ Y γ q K) (hq : 1 ≤ q) (hk : 0 ≤ K) (ht : t ∈ timeBox) :
    ∀ᵐ ω ∂P, (left Y t ω : Measure ℝ) =
      Paths.densityMeasure (fun y => profile Y (time_pos ht) y ω) := by
  have ht' := time_pos ht
  have r := result h hq hk ht
  have hb : ∀ s < t, ∀ y, (∫ ω, back Y t y s ω ∂P) = HeatStart.evolve μ t y := by
    intro s hs y
    obtain ⟨H,Z,hm,h0,hr,_⟩ := h t ht y
    rw [← integral_congr_ae (hr _ hs),expectation hm h0]
  obtain ⟨s,hs,hl,he⟩ := profile_L1 ma ht' r hb
  have hu : Measurable (Function.uncurry (profile Y ht')) :=
    (profile_measurable ma ht').mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hco : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (t:ℝ)) :=
    (NNReal.continuous_coe.tendsto t).comp (tendsto_nhdsWithin_iff.mp hl).1
  have hd : Tendsto (fun n => (t:ℝ) - s n) atTop (𝓝 0) := by
    simpa only [sub_self] using hco.const_sub (t:ℝ)
  filter_upwards [hc,he,profile_aemass ma ht' r] with ω hw hω hi
  have hmp := hu.comp (measurable_prodMk_right (α:=ℝ) (y:=ω))
  simp only [Function.comp_def,Function.uncurry] at hmp
  have hν : Tendsto (fun n => Y (s n) ω) atTop (𝓝 (Function.leftLim (fun s => Y s ω) t)) :=
    (hw.tendsto_nhdsLT_leftLim _).comp hl
  unfold back at hω
  unfold left
  exact identify (ν:=fun n => Y (s n) ω) (d:=fun n => (t:ℝ)-s n)
    (w:=fun x => profile Y ht' x ω) hν (fun n => sub_pos.mpr (NNReal.coe_lt_coe.mpr (hs n))) hd hmp hi hω

theorem density (ma : Adapted F Y) (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω))
    (hm : ∀ s, Measurable (X s)) (hx : ∀ ω, IsCadlag (fun s => X s ω))
    (he : ∀ᵐ ω ∂P, ∀ s, X s ω = Y s ω)
    (h : Maximal P F μ Y γ q K) (hq : 1 ≤ q) (hk : 0 ≤ K) (ht : t ∈ timeBox) :
    ∀ᵐ ω ∂P, (left Y t ω : Measure ℝ) = Paths.densityMeasure (DS5.Box.terminal X t ω) := by
  have hs : Measurable (fun p : ℝ × Ω => fld (DS5.Box.terminal X) (p.2,t,p.1)) :=
    (DS5.Box.terminal_meas hm hx).comp (show Measurable (fun p : ℝ × Ω => (p.2,t,p.1)) by fun_prop)
  have mv : Measurable (fun p : ℝ × Ω => (profile Y (time_pos ht) p.1 p.2 : ℝ)) :=
    ((profile_measurable ma (time_pos ht)).mono
      (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl).coe_nnreal_real
  have u : ∀ᵐ p ∂(volume : Measure ℝ).prod P, fld (DS5.Box.terminal X) (p.2,t,p.1) =
      (profile Y (time_pos ht) p.1 p.2 : ℝ) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hs mv)).mpr ?_
    filter_upwards with y
    obtain ⟨H,Z,_,_,hb,hl,_⟩ := h t ht y
    filter_upwards [he,hl,along (time_pos ht) hb hl,
      ae_all_iff.mpr fun n => hb _ (sample_lt (time_pos ht) n)] with ω he' hw ee hh
    have a : Tendsto (fun n => slice X (delay n) y (ω,t)) atTop (𝓝 (H t ω)) := by
      apply (hw.comp (sample_tendsto (time_pos ht))).congr'
      filter_upwards [slice_eventually (time_pos ht) y ω he'] with n hn
      exact (hh n).trans hn.symm
    rw [fld,DS5.Box.terminal,a.liminf_eq,← ee,Real.toNNReal_coe]
  have k := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae u)
  filter_upwards [k,profile_left ma hc h hq hk ht] with ω hw hd
  rw [hd]
  apply withDensity_congr_ae
  filter_upwards [hw] with y hy
  exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (NNReal.coe_injective hy.symm)

#print axioms result
#print axioms profile_left
#print axioms density
end DS5.Peak
