import Unified.Theory12.Frame

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {T ξ γ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {W : WhiteNoise P F}
    {u : ℝ≥0 → Ω → ℝ → ℝ} {n : ℕ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {M : ℝ → Ω → sites n → ℝ}

def lineStart (μ : Measure ℝ) (p : ℝ × ℝ) := ∫ y, heatKernel p.1 (p.2-y) ∂μ

def lineMild (W : WhiteNoise P F) (μ : Measure ℝ) (T ξ γ : ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    Reads W (fun ω => row (frame T u) p ω - lineStart μ p)
      (fun z => freeImpulse T z.1 z.2.2 p * burn T ξ γ u z)

theorem seed_sub (hn : 0 < n) {p : ℝ × ℝ} (hp : p ∈ slab T) :
    startValue n μ p.1 p.2 - lineStart μ p = seedError μ n T p := by
  have hi : Integrable (fun y => density (box n) n p.1 p.2 y) μ := by
    refine (integrable_const (cap p.1)).mono'
      (density_joint n measurable_const measurable_const measurable_id).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (density_nonneg _ _ hp.1.1.le _ _)]
    exact density_cap _ hn hp.1.1 _ _
  have hg : Integrable (fun y => heatKernel p.1 (p.2-y)) μ := by
    refine (integrable_const (cap p.1)).mono'
      (heat_joint measurable_const measurable_const measurable_id).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heat_cap hp.1.1 _ _
  unfold startValue lineStart seedError
  rw [← integral_sub hi hg]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    have he : p + (-(0:ℝ), (0:ℝ)) = p := by ext <;> simp
    simp only [impulse, he, Set.indicator_of_mem hp, err]

theorem grid_frame (h : CellLaw W μ T ξ γ X M) (hn : 0 < n) {p : ℝ × ℝ} (hp : p ∈ slab T) :
    Reads W (fun ω => row (frame T (cellField X)) p ω - startValue n μ p.1 p.2)
      (fun z => gridImpulse n T z.1 z.2.2 p * burn T ξ γ (cellField X) z) := by
  refine reads_congr (grid_mild h hn (t := p.1) ⟨hp.1.1.le,hp.1.2.le⟩ p.2)
    (ae_of_all _ fun ω => ?_) ?_
  · simp only [row,frame_value,ite_eq_left hp.1]
  filter_upwards [noise_time_ne P] with z hz
  by_cases h0 : 0 < z.1
  · by_cases ht : z.1 < p.1
    · have H : z.1 ∈ Set.Ioo 0 T := ⟨h0,ht.trans hp.1.2⟩
      have he : p + (-z.1,(0:ℝ)) ∈ slab T := ⟨⟨by change 0 < p.1 + -z.1; linarith,
        by change p.1 + -z.1 < T; linarith [hp.1.2]⟩,Set.mem_univ _⟩
      have hi : z.1 ∈ Set.Ico 0 p.1 := ⟨h0.le,ht⟩
      simp only [gridImpulse,Set.indicator_of_mem he,Prod.fst_add,Prod.snd_add,add_zero,
        burn,frame_value,ite_eq_left H,before,ite_eq_left hi,forcing,sub_eq_add_neg]
    · have he : p + (-z.1,(0:ℝ)) ∉ slab T := fun h =>
        ht (by have ha : 0 < p.1 + -z.1 := h.1.1; linarith)
      simp [gridImpulse,he,before,ht]
  · have hz' : ¬0 ≤ z.1 := fun h => h0 (lt_of_le_of_ne h hz.symm)
    have hb : z.1 ∉ Set.Ioo 0 T := fun h => h0 h.1
    simp [burn_confined T ξ γ _ z hb,before,hz']

theorem driven_comparison (h : CellLaw W μ T ξ γ X M) (hn : 0 < n)
    (hu : lineMild W μ T ξ γ u) :
    comparison W μ T n (burn T ξ γ u) (frame T (cellField X) - frame T u)
      (burn T ξ γ (cellField X) - burn T ξ γ u) := by
  filter_upwards [hu] with p hp
  intro ht
  refine reads_congr (reads_sub (grid_frame h hn ht) (hp ht))
    (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
  · simp only [row,Pi.sub_apply,← seed_sub hn ht]
    ring
  · simp only [Pi.sub_apply, ← impulse_difference]
    ring

abbrev Lattice (Ω : Type*) := (n : ℕ) → ℝ≥0 → Ω → sites (n+2) → ℝ
abbrev Primitives (Ω : Type*) := (n : ℕ) → ℝ → Ω → sites (n+2) → ℝ

theorem driven_limit (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : Lattice Ω} {M : Primitives Ω}
    (h : ∀ n, CellLaw W μ T ξ γ (X n) (M n))
    (hu : PredictableField F u) (hi : MemLp (frame T u) 2 (planeNoise P))
    (hl : lineMild W μ T ξ γ u) :
    (∀ n, MemLp (frame T (cellField (X n))) 2 (planeNoise P)) ∧
    Tendsto (fun n => ∫ z, (frame T (cellField (X n)) z - frame T u z)^2 ∂planeNoise P)
      atTop (𝓝 0) := by
  let f (n : ℕ) := frame T (cellField (X n)) - frame T u
  let r (n : ℕ) := burn T ξ γ (cellField (X n)) - burn T ξ γ u
  have hp (n : ℕ) := cell_pred (h n) (Nat.succ_pos _)
  have hb := burn_meas T ξ γ hu
  have hj := burn_L2 hξ hg hg' hi
  have hf (n) : confined T (f n) := fun z hz => by
    simp only [f,Pi.sub_apply,frame_confined T _ z hz,sub_zero]
  have hm (n) : Measurable (f n) :=
    (window_pred T (hp n)).measurable_zeroExtend.sub (window_pred T hu).measurable_zeroExtend
  have hr (n) : Measurable (r n) := (burn_meas T ξ γ (hp n)).sub hb
  have hs (n) : confined T (r n) := fun z hz => by
    simp only [r,Pi.sub_apply,burn_confined T ξ γ _ z hz,sub_zero]
  have hk (n) : MemLp (r n) 2 (planeNoise P) := (site_moment (h n) (Nat.succ_pos _)).sub hj
  have hc (n) := driven_comparison (h n) (Nat.succ_pos _) hl
  refine ⟨fun n => ?_, comparison_limit hT hb hj hf hm hr hs hk hc
    (fun n => burn_lip hξ hg hg' T (cellField (X n)) u)⟩
  have he := comparison_L2 (Nat.succ_pos (n+1)) hT hb hj (hf n) (hm n) (hr n) (hs n) (hk n) (hc n)
  simpa only [f, sub_add_cancel] using he.add hi

end Unified.Theory12
