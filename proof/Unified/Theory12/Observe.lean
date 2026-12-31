import Unified.Theory12.Unstop

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F} {T ξ γ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ≥0 → Ω → ℝ → ℝ}

theorem reads_limit {A : ℕ → Ω → ℝ} {B : Ω → ℝ} {c : ℕ → ℝ} {d : ℝ}
    {H : ℕ → ℝ × Ω × ℝ → ℝ} {G : ℝ × Ω × ℝ → ℝ}
    (hc : Tendsto c atTop (𝓝 d))
    (ha : ∀ n, Reads W (fun ω => A n ω - c n) (H n))
    (hb : Reads W (fun ω => B ω - d) G)
    (hl : Tendsto (fun n => ∫ z, (H n z - G z)^2 ∂planeNoise P) atTop (𝓝 0)) :
    TendstoInMeasure P A atTop B := by
  have hs (n : ℕ) := (reads_second (reads_sub (ha n) hb)).2
  choose X hx _ using ha
  obtain ⟨Y,hy,_⟩ := hb
  have hj : Tendsto (fun n => closureIntegral W (X n)) atTop (𝓝 (closureIntegral W Y)) := by
    apply tendsto_sq_norm
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [lp_square, ← hs n]
    apply integral_congr_ae
    filter_upwards [hx n, hy,Lp.coeFn_sub (closureIntegral W (X n)) (closureIntegral W Y)]
      with ω hh he hz
    simp only [hz,Pi.sub_apply,hh,he]
  apply deterministic_plus hc hj
  · intro n
    filter_upwards [hx n] with ω hw
    exact (sub_eq_iff_eq_add'.mp hw)
  · filter_upwards [hy] with ω hw
    exact (sub_eq_iff_eq_add'.mp hw)

omit [IsProbabilityMeasure P] in
theorem burn_limit (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {v : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hi : MemLp (frame T u) 2 (planeNoise P))
    (hv : ∀ n, MemLp (frame T (v n)) 2 (planeNoise P))
    (hl : Tendsto (fun n => ∫ z, (frame T (v n) z - frame T u z)^2 ∂planeNoise P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (burn T ξ γ (v n) z - burn T ξ γ u z)^2 ∂planeNoise P)
      atTop (𝓝 0) := by
  have hh := hl.const_mul (lipSq ξ γ)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
  rw [← integral_const_mul]
  exact integral_mono ((burn_L2 hξ hg hg' (hv n)).sub (burn_L2 hξ hg hg' hi)).integrable_sq
    (((hv n).sub hi).integrable_sq.const_mul _) (burn_lip hξ hg hg' T (v n) u)

def weightedBurn (g : ℝ × ℝ → ℝ) (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (z : ℝ × Ω × ℝ) := g (z.1,z.2.2) * burn T ξ γ u z

omit m in
theorem weighted_causal (g : ℝ × ℝ → ℝ) (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) :
    causal T.toNNReal (weightedBurn g T ξ γ u) := by
  intro z hz
  have ht : z.1 ∉ Set.Ioo 0 T :=
    fun h => hz ⟨Real.toNNReal_pos.mpr h.1, Real.toNNReal_mono h.2.le⟩
  simp only [weightedBurn,burn_confined T ξ γ _ z ht,mul_zero]

theorem grid_test_read {n : ℕ} {X : ℝ≥0 → Ω → sites (n+1) → ℝ}
    {M : ℝ → Ω → sites (n+1) → ℝ}
    (h : CellLaw W μ T ξ γ X M) (hT : 0 < T)
    (hp : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X T.toNNReal ω j) (g : ℝ →ᵇ ℝ) :
    Reads W (fun ω => observe g (cellMeasure (Nat.succ_pos n) (X T.toNNReal ω)) -
      factor (n+1) T μ g) (weightedBurn (gridTest n T g) T ξ γ (cellField X)) := by
  refine reads_congr (grid_terminal h (Nat.succ_pos n) hT.le hp g) EventuallyEq.rfl ?_
  filter_upwards [noise_time_ne P] with z hz
  by_cases ht : z.1 ∈ Set.Ico 0 T
  · have ho : z.1 ∈ Set.Ioo 0 T := ⟨lt_of_le_of_ne ht.1 hz.symm,ht.2⟩
    simp only [weightedBurn,gridTest,burn,frame_value,forcing,before,ite_eq_left ht,
      ite_eq_left ho, ite_eq_left ht.2]
  · have ho : z.1 ∉ Set.Ioo 0 T := fun h => ht ⟨h.1.le,h.2⟩
    simp only [weightedBurn,burn_confined T ξ γ _ z ho,before,ite_eq_right ht,mul_zero]

variable [F.IsRightContinuous] [F.IsComplete P]

def LocalPair (W : WhiteNoise P F) (μ : Measure ℝ) (T ξ γ : ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (N : Ω → FiniteMeasure ℝ) (g : ℝ →ᵇ ℝ) :=
  LocalRead W T.toNNReal (fun ω => observe g (N ω) -
    (∫ y, ∫ x, heatKernel T (x-y) * g x ∂volume ∂μ))
    (weightedBurn (lineTest T g) T ξ γ u)

theorem gaussian_pair_limit (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : Lattice Ω} {M : Primitives Ω} (h : ∀ n, CellLaw W μ T ξ γ (X n) (M n))
    (hp : ∀ n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X n T.toNNReal ω j)
    (hu : PredictableField F u) (hi : LocallySquareIntegrable P u) (hl : LocalLine W μ T ξ γ u)
    {N : Ω → FiniteMeasure ℝ} (g : ℝ →ᵇ ℝ) (ht : LocalPair W μ T ξ γ u N g) :
    TendstoInMeasure P (fun n ω => observe g (cellMeasure (Nat.succ_pos (n+1)) (X n T.toNNReal ω)))
      atTop (fun ω => observe g (N ω)) := by
  obtain ⟨hf,hx,he⟩ := gaussian_field_limit hT hξ hg hg' h hu hi hl
  have hm : Measurable (fun z : ℝ × Ω × ℝ => (z.1,z.2.2)) := by fun_prop
  have hb := burn_L2 hξ hg hg' hf
  have ht' := unclip_read ht (weighted_causal _ _ _ _ _)
    (weight_L2 (line_meas T g) (line_bound T g) hm hb)
  exact reads_limit ((factor_limit μ hT g).comp (tendsto_add_atTop_nat 2))
    (fun n => grid_test_read (h n) hT (hp n) g) ht'
    (test_varying_succ T g hm hb (fun n => site_moment (h n) (Nat.succ_pos _))
      (burn_limit hξ hg hg' hf hx he))

theorem gaussian_weak_limit {ι : Type*} [Countable ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : ι → Lattice Ω} {M : ι → Primitives Ω} {u : ι → ℝ≥0 → Ω → ℝ → ℝ}
    {N : Ω → ι → FiniteMeasure ℝ}
    (h : ∀ i n, CellLaw W (μ i) T ξ γ (X i n) (M i n))
    (hp : ∀ i n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X i n T.toNNReal ω j)
    (hu : ∀ i, PredictableField F (u i)) (hi : ∀ i, LocallySquareIntegrable P (u i))
    (hl : ∀ i, LocalLine W (μ i) T ξ γ (u i))
    (ht : ∀ i g, LocalPair W (μ i) T ξ γ (u i) (fun ω => N ω i) g)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n i => cellMeasure (Nat.succ_pos (s (r n)+1)) (X i (s (r n)) T.toNNReal ω))
        atTop (𝓝 (N ω)) :=
  joint_weak_subseq (M := fun n ω i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω))
    (N := N) (fun i j => gaussian_pair_limit hT hξ hg hg' (h i) (hp i) (hu i) (hi i) (hl i)
      (probe j) (ht i (probe j))) s hs

end Unified.Theory12
