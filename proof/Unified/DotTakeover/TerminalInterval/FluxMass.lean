import MarkedFlux

/-! The terminal estimate only tests the increment against the constant one.
Summing on the killed lattice retains the favourable boundary flux. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.TerminalInterval.StableMass
open Theory11 (Model Forever forever_order heat_int)
open Theory12.DC30 (gapFlux gapBalance finite_heat_dissipation marked_flux_sign marked_total_bound)

variable {I : Finset ℤ}

theorem heat_gap (M : Model I) (x y : Theory11.State I) (i : I) :
    Theory11.heat M x i - Theory11.heat M y i = Theory11.heat M (x-y) i := by
  have hzero (j : ℤ) : Theory11.ext0 (x-y) j = Theory11.ext0 x j - Theory11.ext0 y j := by
    unfold Theory11.ext0
    split <;> simp
  simp only [Theory11.heat,hzero,Pi.sub_apply]
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {N : Stable.MarkedPRM α P F} {M : Model I}
    {a b : Theory11.State I} {X Y : Ω → Theory11.Path I}

theorem sum_gap_balance (hba : b ≤ a)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ((∑ i, X ω t i) - ∑ i, Y ω t i) - ((∑ i, a i) - ∑ i, b i) ≤
      ∑ i, gapBalance M X Y i 0 t ω := by
  filter_upwards [forever_order (isStoppingTime_const F 0) hy hx] with ω ho
  have hi (i : I) : IntegrableOn (gapFlux M X Y i ω) (Ioc 0 t) Theory11.clock :=
    (heat_int M i ((hx t).paths ω) 0 t).sub (heat_int M i ((hy t).paths ω) 0 t)
  have hd : (∑ i, ∫ r in Ioc (0:ℝ≥0) t, gapFlux M X Y i ω r ∂Theory11.clock) ≤ 0 := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_nonpos
    intro r
    simp only [gapFlux,heat_gap]
    exact finite_heat_dissipation M (sub_nonneg.mpr (ho hba r bot_le).1)
  have x0 : X ω 0 = a := (hx t).start ω
  have y0 : Y ω 0 = b := (hy t).start ω
  simp only [gapBalance,x0,y0,Finset.sum_sub_distrib]
  linarith only [hd]

set_option maxHeartbeats 900000 in
/-- Weighted contraction under the original marked law. The terminal test
may be evaluated at any deterministic time v. -/
theorem marked_mass_sign (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y) (t v : ℝ≥0)
    {ψ : Theory11.State I → ℝ} {C : ℝ} (hψ : Measurable ψ)
    (hd : Antitone ψ) (hp : ∀ x, 0 ≤ ψ x) (hc : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun ω => ((∑ i, X ω t i) - ∑ i, Y ω t i) * ψ (Y ω v)) P ∧
    (∫ ω, ((∑ i, X ω t i) - ∑ i, Y ω t i) * ψ (Y ω v) ∂P) ≤
      ((∑ i, a i) - ∑ i, b i) * ∫ ω, ψ (Y ω v) ∂P := by
  let w : Ω → ℝ := fun ω => ψ (Y ω v)
  let c : ℝ := (∑ i, a i) - ∑ i, b i
  let D : Ω → ℝ := fun ω => (∑ i, X ω t i) - ∑ i, Y ω t i
  let R (i : I) (ω : Ω) := gapBalance M X Y i 0 t ω * w ω
  have mw : AEStronglyMeasurable w P :=
    (hψ.comp (((hy v).adapted v).mono (F.le v) le_rfl)).aestronglyMeasurable
  have bw : ∀ᵐ ω ∂P, ‖w ω‖ ≤ C := ae_of_all _ (fun _ => hc _)
  have iw : Integrable w P := Integrable.of_bound mw C bw
  have idw : Integrable (fun ω => D ω * w ω) P :=
    ((marked_total_bound (hb.trans hba) hx t).1.sub
      (marked_total_bound hb hy t).1).mul_bdd mw bw
  have hr (i : I) : Integrable (R i) P ∧ (∫ ω, R i ω ∂P) ≤ 0 :=
    marked_flux_sign hba hb hx hy i (show 0 ≤ t from bot_le) v hψ hd hp hc
  have hsum : Integrable (fun ω => ∑ i, R i ω) P :=
    integrable_finsetSum _ (fun i _ => (hr i).1)
  have bound : (∫ ω, D ω * w ω - c * w ω ∂P) ≤ ∫ ω, ∑ i, R i ω ∂P := by
    refine integral_mono_ae (idw.sub (iw.const_mul _)) hsum ?_
    filter_upwards [sum_gap_balance hba hx hy t] with ω h
    change D ω * w ω - c * w ω ≤ ∑ i, gapBalance M X Y i 0 t ω * w ω
    rw [← sub_mul,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h (hp _)
  rw [integral_sub idw (iw.const_mul c),integral_const_mul,
    integral_finsetSum _ (fun i _ => (hr i).1)] at bound
  exact ⟨idw,sub_nonpos.mp (bound.trans (Finset.sum_nonpos fun i _ => (hr i).2))⟩

end Unified.TerminalInterval.StableMass
