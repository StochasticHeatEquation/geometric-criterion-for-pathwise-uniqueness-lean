import Unified.DotTakeover.G04Laplace.G04GridDualSumR3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid

theorem measurable_countable_choice {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (k : A → ℕ) (hk : Measurable k) (g : ℕ → A → B) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun z => g (k z) z) := by
  intro U hU
  have he : (fun z => g (k z) z) ⁻¹' U = ⋃ i : ℕ, (k ⁻¹' {i}) ∩ (g i ⁻¹' U) := by
    ext z
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    exact ⟨fun hz => ⟨k z,rfl,hz⟩,by rintro ⟨i,hi,hz⟩; subst i; exact hz⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (hk (measurableSet_singleton _)).inter (hg i hU)

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {V : Paths.Process E}
    {σ : E → WithTop ℝ≥0} {R T : ℝ≥0} {B : Set Ω} {b : Branch} {ε h : ℝ}

theorem gridDualRead_meas (hX : Adapted F X) (hV : Adapted G V) (he : 0 < ε) (n : ℕ) :
    Measurable (fun z : E × (ℝ × ℝ) => gridDualRead P B X V R T b ε h n z.1 z.2) := by
  let g (i : ℕ) (z : E × (ℝ × ℝ)) := ∫⁻ ω in B,
    dualRead V (X (R-mesh T n (i+1))) b ε h (mesh T n (i+1)) ((ω,z.1),z.2) ∂P
  have hg (i : ℕ) : Measurable (g i) := by
    have hg0 := dualRead_meas hV (X (R-mesh T n (i+1))) ((hX _).mono (F.le _) le_rfl) b he h (mesh T n (i+1))
    have hg1 : Measurable (fun z : (E × (ℝ × ℝ)) × Ω =>
      dualRead V (X (R-mesh T n (i+1))) b ε h (mesh T n (i+1)) ((z.2,z.1.1),z.1.2)) :=
      hg0.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
    exact hg1.lintegral_prod_right' (ν:=P.restrict B)
  exact measurable_countable_choice _ ((meshIndex_meas T n).comp measurable_snd.fst.real_toNNReal) g hg

theorem gridForwardRead_meas (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hV : Adapted G V) (α j : ℝ) (n : ℕ) :
    Measurable (gridForwardRead P Q B X u V σ R T α j h n) := by
  let g (i : ℕ) (s : ℝ) := ∫⁻ ζ in aliveEvent σ (mesh T n i),
    forwardRead P B X u (V (mesh T n i)) R (R-mesh T n i) α j h ((R-s).toNNReal,ζ) ∂Q
  have hg (i : ℕ) : Measurable (g i) := by
    have h0 := forwardRead_meas (P:=P) (B:=B) hX hu (V (mesh T n i))
      ((hV _).mono (G.le _) le_rfl) R (R-mesh T n i) α j h
    have hmap : Measurable (fun z : ℝ × E => ((R-z.1).toNNReal,z.2)) :=
      (measurable_const.sub measurable_fst).real_toNNReal.prodMk measurable_snd
    exact (h0.comp hmap).lintegral_prod_right' (ν:=Q.restrict (aliveEvent σ (mesh T n i)))
  exact measurable_countable_choice _ ((meshIndex_meas T n).comp measurable_real_toNNReal) g hg

/-- Iterated dominated convergence on a genuinely random finite clock
with its uniform stopped cap. No measurable limit representative is
required, only the original a.e. convergence. -/
theorem finiteKernel_dominated_limit {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
    {Q : Measure A} [IsFiniteMeasure Q]
    (M : A → FiniteMeasure C) (hM : Measurable M) {cap K : ℝ≥0∞} (hc : cap ≠ ∞) (hK : K ≠ ∞)
    (hcap : ∀ᵐ ζ ∂Q, (M ζ).toMeasure univ ≤ cap)
    {f : ℕ → A × C → ℝ≥0∞} {g : A × C → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (hbound : ∀ᶠ n in atTop, ∀ᵐ ζ ∂Q, ∀ᵐ p ∂(M ζ).toMeasure, f n (ζ,p) ≤ K)
    (hlim : ∀ᵐ ζ ∂Q, ∀ᵐ p ∂(M ζ).toMeasure,
      Tendsto (fun n => f n (ζ,p)) atTop (𝓝 (g (ζ,p)))) :
    Tendsto (fun n => ∫⁻ ζ, ∫⁻ p, f n (ζ,p) ∂(M ζ).toMeasure ∂Q) atTop
      (𝓝 (∫⁻ ζ, ∫⁻ p, g (ζ,p) ∂(M ζ).toMeasure ∂Q)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  have hb : ∀ n, ∀ᵐ ζ ∂Q, ∀ᵐ p ∂(M ζ).toMeasure, f (n+N) (ζ,p) ≤ K :=
    fun n => hN _ (Nat.le_add_left _ _)
  have hb' := ae_all_iff.mpr hb
  rw [← tendsto_add_atTop_iff_nat N]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => K*cap)
  · intro n
    exact finiteKernel_lintegral_meas_general M hM _ (hf _)
  · intro n
    filter_upwards [hb n,hcap] with ζ hz hcz
    calc
      _ ≤ ∫⁻ p, K ∂(M ζ).toMeasure := lintegral_mono_ae hz
      _ = K*(M ζ).toMeasure univ := lintegral_const _
      _ ≤ _ := by gcongr
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hc) (measure_ne_top _ _)
  · filter_upwards [hb',hlim] with ζ hz hlimz
    apply tendsto_lintegral_of_dominated_convergence (fun _ => K)
    · intro n
      exact (hf _).comp measurable_prodMk_left
    · exact hz
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top hK (measure_ne_top _ _)
    · exact hlimz.mono fun p hp => (tendsto_add_atTop_iff_nat N).mpr hp

end G04.Dual.Grid
#print axioms G04.Dual.Grid.meshIndex_meas
#print axioms G04.Dual.Grid.gridDualRead_meas
#print axioms G04.Dual.Grid.gridForwardRead_meas
#print axioms G04.Dual.Grid.finiteKernel_dominated_limit
