import Actual.MeasureSequence
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}

variable {B : Type*} [TopologicalSpace B]

def cut (k : ℕ) (x : B × ArrayR) : B × ArrayR :=
  (x.1,fun i => if i < k then x.2 i else 0)

theorem cut_cont (k : ℕ) : Continuous (cut (B:=B) k) := by
  refine continuous_fst.prodMk (continuous_pi fun i => ?_)
  by_cases h : i < k
  · simpa only [ite_eq_left h,Function.comp_def] using ((continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : B × ArrayR → ArrayR)))
  simp [h,continuous_const]

omit [TopologicalSpace B] in
theorem cut_le {k l : ℕ} (h : k ≤ l) (x : B × ArrayR) : cut k (cut l x) = cut k x := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i < k
  · simp [cut,hi,hi.trans_le h]
  simp [cut,hi]

theorem cut_iff {Y : ℕ → B × ArrayR} {x : B × ArrayR} :
    Tendsto (fun k => cut k (Y k)) atTop (𝓝 x) ↔ Tendsto Y atTop (𝓝 x) := by
  rw [Prod.tendsto_iff,Prod.tendsto_iff Y,tendsto_pi_nhds,tendsto_pi_nhds]
  have h (i) : (fun k => (cut k (Y k)).2 i) =ᶠ[atTop] fun k => (Y k).2 i := by
    filter_upwards [eventually_gt_atTop i] with k hk using ite_eq_left hk
  exact and_congr Iff.rfl (forall_congr' fun i => tendsto_congr' (h i))

def cylinder (s : Set (B × ArrayR)) (k : ℕ) :=
  cut k ⁻¹' closure (cut k '' s)

theorem cylinder_anti (s : Set (B × ArrayR)) : Antitone (cylinder s) := by
  intro k l h x hx
  have hm : MapsTo (cut k) (cut l '' s) (cut k '' s) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,(cut_le h y).symm⟩
  have hz := hm.closure (cut_cont _) (show cut l x ∈ closure (cut l '' s) from hx)
  rwa [cut_le h] at hz

theorem cylinder_closed [TopologicalSpace.MetrizableSpace B] {s : Set (B × ArrayR)}
    (hs : IsClosed s) : (⋂ k, cylinder s k) ⊆ s := by
  let := TopologicalSpace.metrizableSpaceMetric (B × ArrayR)
  intro x hx
  have step (k : ℕ) : ∃ y ∈ s, dist (cut k x) (cut k y) < 1/((k:ℝ)+1) := by
    have hx' : cut k x ∈ closure (cut k '' s) := mem_iInter.mp hx k
    obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hx' (1/((k:ℝ)+1)) (by positivity)
    exact ⟨y,hy,h⟩
  choose y hy hd using step
  have ht : Tendsto (fun k => cut k x) atTop (𝓝 x) :=
    (cut_iff (Y:=fun _ => x)).mpr tendsto_const_nhds
  exact hs.mem_of_tendsto ((cut_iff (Y:=y)).mp (tendsto_of_tendsto_of_dist ht
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (hd k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat))) (.of_forall hy)

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
variable [MeasurableSpace B] [BorelSpace B]
    [TopologicalSpace.MetrizableSpace B] {Y : ∀ n, Ωn n → B × ArrayR} {Z : Ω → B × ArrayR}

/-- Weak convergence of all prefixes gives weak convergence of the entire
record. The tails of the arrays need no uniform bound. -/
theorem law_of_prefix (hy : ∀ n, AEMeasurable (Y n) (Pn n)) (hz : AEMeasurable Z P)
    (h : ∀ k, TendstoInDistribution (fun n => cut k ∘ Y n) atTop (cut k ∘ Z) Pn P) :
    TendstoInDistribution Y atTop Z Pn P := by
  let := TopologicalSpace.metrizableSpaceMetric (B × ArrayR)
  refine ⟨hy,hz,tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro s hs
  have hc (k) : IsClosed (cylinder s k) := isClosed_closure.preimage (cut_cont _)
  have hi := tendsto_measure_iInter_atTop (μ:=P.map Z) (fun k =>
    (hc k).measurableSet.nullMeasurableSet) (cylinder_anti s) ⟨0,measure_ne_top _ _⟩
  simp only [Measure.coe_toProbabilityMeasure]
  refine le_trans (ge_of_tendsto' hi ?_) (measure_mono (cylinder_closed hs))
  intro k
  rw [Function.comp_apply,Measure.map_apply_of_aemeasurable hz (hc k).measurableSet]
  refine le_trans (limsup_le_limsup ?_) (closed_limsup (h k) (isClosed_closure (s:=cut k '' s)))
  filter_upwards with n
  rw [Measure.map_apply_of_aemeasurable (hy n) hs.measurableSet]
  exact measure_mono fun ω hw => subset_closure ⟨Y n ω,hw,rfl⟩

end SHEClosed.Actual.Slice
