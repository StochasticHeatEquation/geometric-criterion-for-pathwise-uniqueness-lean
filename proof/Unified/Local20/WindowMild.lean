import Unified.Local20.WindowJump

/-! Identification of the initial heat difference and of the two restarted
mild equations on the unit strip, without sampling an endpoint density. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {M N : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}

theorem diff_decomp (μ ν : FiniteMeasure ℝ) :
    (posStart (diff μ ν) : Measure ℝ) + (ν : Measure ℝ) =
    (negStart (diff μ ν) : Measure ℝ) + (μ : Measure ℝ) := by
  apply Measure.ext
  intro A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [add_apply,add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change (posStart (diff μ ν) : Measure ℝ).real A + (ν : Measure ℝ).real A =
    (negStart (diff μ ν) : Measure ℝ).real A + (μ : Measure ℝ).real A
  rw [(jordan_eval _ hA).1,(jordan_eval _ hA).2,diff,Measure.toSignedMeasure_sub_apply hA]
  ring

theorem signed_heat (μ ν : FiniteMeasure ℝ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (k x y : ℝ) :
    HeatStart.evolve (posStart (zoomSigned μ ν d k x)) r y -
      HeatStart.evolve (negStart (zoomSigned μ ν d k x)) r y =
      d^(-k) * (HeatStart.evolve μ (d*r) (x+Real.sqrt d*y) -
        HeatStart.evolve ν (d*r) (x+Real.sqrt d*y)) := by
  have he := congrArg (fun m : Measure ℝ =>
    ∫ z, heatKernel (d*r) (x+Real.sqrt d*y-z) ∂m) (diff_decomp μ ν)
  have hi (ξ : FiniteMeasure ℝ) := HeatStart.slice_integrable ξ (mul_pos hd hr) (x+Real.sqrt d*y)
  rw [integral_add_measure (hi _) (hi ν),integral_add_measure (hi _) (hi μ)] at he
  unfold HeatStart.evolve
  rw [(jordan_map μ ν hd k x).1,(jordan_map μ ν hd k x).2,heatZoom _ hd hr,heatZoom _ hd hr,
    ← mul_sub]
  apply congrArg (d^(-k) * ·)
  unfold HeatStart.evolve
  linarith

omit m in
theorem zoom_rep (hh : 0 < h) (k x : ℝ) {ω : Ω}
    (hs : Conv.Represents h μ (Shift.density τ u) M ω) :
    ∀ᵐ p ∂slab, zoom u h k τ x ω p =
      (h:ℝ)^(-k) * (HeatStart.evolve μ (h*p.1) (x+Real.sqrt h*p.2) +
        M h ω (coord h 0 x p)) := by
  have hm : physical h 0 = Clock.spaceTime h := by simp [physical,Clock.spaceTime]
  have ht := hs.2.2
  rw [← hm] at ht
  filter_upwards [(coord_ac (d := h) hh 0 x).ae ht,slab_interior] with p hw hp
  simp only [zoom,height,val,coord,Prod.map,zero_add,Shift.density] at hw ⊢
  rw [Real.toNNReal_add (τ ω).coe_nonneg (mul_nonneg h.coe_nonneg hp.1.le),
    Real.toNNReal_coe,hw]

omit [IsProbabilityMeasure P] in
theorem mild_scale (hh : 0 < h)
    (hx : ∀ᵐ ω ∂P, Conv.Represents h (X (τ ω) ω) (Shift.density τ u) M ω)
    (hy : ∀ᵐ ω ∂P, Conv.Represents h (Y (τ ω) ω) (Shift.density τ v) N ω)
    (hj : ∀ᵐ ω ∂P, ∀ t, dilation hh k x (M t ω - N t ω) = L (t/h) ω) :
    Mild P (start (posStart ∘ signed X Y τ h k x) - start (negStart ∘ signed X Y τ h k x))
      L (zoom u h k τ x - zoom v h k τ x) := by
  filter_upwards [hx,hy,hj] with ω hu hv hw
  let σ := signed X Y τ h k x ω
  let A := restrictHeat (Conv.init 1 (posStart σ))
  let B := restrictHeat (Conv.init 1 (negStart σ))
  have ht := hw h
  rw [div_self hh.ne'] at ht
  change (A - B + L 1 ω : Hilbert) =ᵐ[slab] _
  rw [← ht]
  filter_upwards [Lp.coeFn_add (A-B) (dilation hh k x (M h ω-N h ω)),Lp.coeFn_sub A B,
    init_weighted (posStart σ),init_weighted (negStart σ),dilation_ae hh k x (M h ω-N h ω),
    coord_ae hh x (Lp.coeFn_sub (M h ω) (N h ω)),zoom_rep hh k x hu,zoom_rep hh k x hv,
    slab_interior] with p ha hb hc hd he hf hg hi hp
  rw [ha,Pi.add_apply,hb,Pi.sub_apply]
  change A p - B p + dilation hh k x (M h ω-N h ω) p =
    weight p * (zoom u h k τ x ω p - zoom v h k τ x ω p)
  unfold A B
  rw [hc,hd,he,hg,hi,← mul_sub]
  unfold σ signed startAt sample
  rw [signed_heat _ _ (d := h) hh hp.1]
  have eq : transform h k x (M h ω-N h ω) p =
      weight p * ((h:ℝ)^(-k) * ((M h ω-N h ω : Conv.Space) (coord h 0 x p))) := rfl
  rw [eq,hf,Pi.sub_apply]
  ring

end Unified.Local20.Window

#check Unified.Local20.Window.mild_scale
#print axioms Unified.Local20.Window.signed_heat
#print axioms Unified.Local20.Window.mild_scale
