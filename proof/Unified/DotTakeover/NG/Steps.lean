import Unified.DotTakeover.NG.Physical
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

section Means
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {x y : ℝ}

def Mean (P : Measure Ω) (U : Ω → ℝ) (x : ℝ) :=
  Integrable U P ∧ (∫ ω, U ω ∂P) = x

theorem Mean.congr (h : Mean P U x) (he : U =ᵐ[P] V) (hx : x = y) : Mean P V y :=
  ⟨h.1.congr he, (integral_congr_ae he.symm).trans (h.2.trans hx)⟩

theorem Mean.add (h : Mean P U x) (g : Mean P V y) : Mean P (fun ω => U ω + V ω) (x+y) :=
  ⟨h.1.add g.1,by rw [integral_add h.1 g.1,h.2,g.2]⟩

theorem Mean.sub (h : Mean P U x) (g : Mean P V y) : Mean P (fun ω => U ω - V ω) (x-y) :=
  ⟨h.1.sub g.1,by rw [integral_sub h.1 g.1,h.2,g.2]⟩

theorem Mean.scale (h : Mean P U x) (c : ℝ) : Mean P (fun ω => c * U ω) (c*x) :=
  ⟨h.1.const_mul c,by rw [integral_const_mul,h.2]⟩

theorem Mean.sum {ι : Type*} {s : Finset ι} {Z : ι → Ω → ℝ} {z : ι → ℝ}
    (h : ∀ i ∈ s, Mean P (Z i) (z i)) :
    Mean P (fun ω => ∑ i ∈ s, Z i ω) (∑ i ∈ s, z i) := by
  have hi := fun i hi => (h i hi).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (Finset.sum_congr rfl fun i hi => (h i hi).2)⟩

end Means

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

variable {l r : ℝ≥0} {H : Ω → ℝ} {D : ℝ}

theorem read_step (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hlr : l ≤ r)
    (hm : Measurable[F l] H) (hb : ∀ᵐ ω ∂P, |H ω| ≤ D) :
    let σ := shapeStop X u a (2*γ) n T t
    Mean P (fun ω => H ω * (readAt X σ f r ω - readAt X σ f l ω))
      (∫ p, cell Prod.fst clock H (heatDrift X f) l r p ∂stopped P σ) := by
  intro σ
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  let Y := fun v : ℝ≥0 => Theory09.driftAt X σ f v
  have he (v) : Y v =ᵐ[P] fun ω =>
      ∫ s in Ioc (0:ℝ) (endTime σ v ω:ℝ), heatDrift X f (ω,s) := by
    filter_upwards [S.paths.cadlag] with ω hw
    simp only [Y,Theory09.driftAt,Real.toNNReal_coe,heatDrift,integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Mild.current_eq_left hw)] with s hs
    exact congrArg (fun ν => Gaussian.pair ν (deriv (deriv f))) hs
  have hv := primitive_step hσ ht (heat_integrable S ha n T t hf) he hlr
    (hm.mono (F.le _) le_rfl) hb
  obtain ⟨hi,hz⟩ := center (coord_data S ha n T t hf).1 hlr hm hb
  have hc : Mean P (fun ω => H ω * diff (stoppedProcess (Theory09.residual μ X f) σ) l r ω)
      0 := ⟨hi,by simpa using hz univ MeasurableSet.univ⟩
  apply (Mean.add hv hc).congr _ (add_zero _)
  filter_upwards with ω
  simp only [Y,diff,split_read μ,Real.toNNReal_coe]
  ring

theorem square_step (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hlr : l ≤ r)
    (hm : Measurable[F l] H) (hb : ∀ᵐ ω ∂P, |H ω| ≤ D) :
    let σ := shapeStop X u a (2*γ) n T t
    Mean P (fun ω => H ω * diff (noise μ X σ f) l r ω ^ 2)
      (2 * ∫ p, cell (Prod.fst ∘ Prod.fst) (clock ∘ Prod.fst)
        H (cov u γ f f) l r p ∂(stopped P σ).prod volume) := by
  intro σ
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have hle : σ ≤ energyStop (rootRate u (2*γ)) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  have hi := cov_integrable S ha n T t hf hf
  have hm' := hm.mono (F.le _) le_rfl
  have he (v) : bracket u γ σ f v =ᵐ[P] fun ω =>
      ∫ s in Ioc (0:ℝ) (endTime σ v ω:ℝ), 2 * ∫ y, cov u γ f f ((ω,s),y) :=
    Eventually.of_forall (bracket_integral S.paths.predictable hle hf v)
  have hv := primitive_step hσ ht (hi.integral_prod_left.const_mul 2) he hlr hm' hb
  obtain ⟨C,hC⟩ := bounded S ha n T t hf
  obtain ⟨hi',hz⟩ := residual_center hC hlr hm hb
  have hc : Mean P (fun ω => H ω * err (noise μ X σ f) (bracket u γ σ f) l r ω)
      0 := ⟨hi',by simpa using hz univ MeasurableSet.univ⟩
  apply (Mean.add hv hc).congr
  · filter_upwards with ω
    unfold err
    ring
  rw [add_zero,← cell_prod (fst_stop hσ) clock_meas hi hm' hb,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : clock p ∈ Ioc l r <;> simp [cell,indicator,h]
  ring

theorem cov_step (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) (hlr : l ≤ r)
    (hm : Measurable[F l] H) (hb : ∀ᵐ ω ∂P, |H ω| ≤ D) :
    let σ := shapeStop X u a (2*γ) n T t
    Mean P (fun ω => H ω * (diff (noise μ X σ f) l r ω * diff (noise μ X σ g) l r ω / 2))
      (∫ p, cell (Prod.fst ∘ Prod.fst) (clock ∘ Prod.fst)
        H (cov u γ f g) l r p ∂(stopped P σ).prod volume) := by
  intro σ
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have hs : Gaussian.IsTest (f + g) := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  have ci {v} (hv : Gaussian.IsTest v) := cell_integrable
    ((fst_stop hσ).comp Measure.quasiMeasurePreserving_fst) (clock_meas.comp measurable_fst)
    (cov_integrable S ha n T t hv hv) (hm.mono (F.le _) le_rfl) hb l r
  have sqr {v} (hv : Gaussian.IsTest v) := square_step S ha n T t hv hlr hm hb
  apply ((((sqr hs).sub (sqr hf)).sub (sqr hg)).scale (1/4)).congr
  · filter_upwards [noise_add S.paths σ hf hg] with ω he
    dsimp only [σ] at he ⊢
    simp only [diff,he]
    ring
  erw [← mul_sub,← mul_sub,← integral_sub (ci hs) (ci hf),
    ← integral_sub ((ci hs).sub (ci hf)) (ci hg),← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : clock p.1 ∈ Ioc l r <;> simp [cell,indicator,h,cov]
  ring

end Unified.NG
