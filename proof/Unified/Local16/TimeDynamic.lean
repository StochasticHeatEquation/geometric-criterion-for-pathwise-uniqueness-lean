import Unified.Local16.TimeLimit
import Unified.MildStable

open MeasureTheory Set Filter Topology Unified.Mild Unified.Gaussian Unified.Clock
open scoped NNReal
noncomputable section
namespace Unified.Local16.WeakTime

variable {T : ℝ≥0} {φ ψ : Family} {A : ℝ}

theorem Smooth.drift (h : Smooth T φ ψ A) {Y : Trajectory} (hy : IsCadlag Y)
    (hi : ∀ R, IntegrableOn (rate Y (trim R φ) (trim R ψ)) (Ioc (0:ℝ) T) volume) :
    IntegrableOn (rate Y φ ψ) (Ioc (0:ℝ) T) volume ∧
    Tendsto (fun R => ∫ s in Ioc (0:ℝ) T, rate Y (trim R φ) (trim R ψ) s)
      atTop (𝓝 (∫ s in Ioc (0:ℝ) T, rate Y φ ψ s)) := by
  obtain ⟨C,hC⟩ := h.regular
  obtain ⟨L,hL⟩ := below_some_level hy T
  let K := ‖(1/2:ℝ)‖ * (C * L) + C * L
  let M := volume.restrict (Ioc (0:ℝ) (T:ℝ))
  have hb (R : ℕ) : ∀ᵐ s ∂M, ‖rate Y (trim R φ) (trim R ψ) s‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hb := (hC R).bound s (Ioc_subset_Icc_self hs)
    have hm := mul_le_mul_of_nonneg_left (hL _ ⟨bot_le,ht⟩).le (hC R).pos
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((pairing_bound (fun x => (hb x).2.2) _).trans hm) (norm_nonneg _)
    · exact (pairing_bound (fun x => (hb x).2.1) _).trans hm
  have hm (R : ℕ) : AEStronglyMeasurable (rate Y (trim R φ) (trim R ψ)) M :=
    (hi R).aestronglyMeasurable
  have hk : Integrable (fun _ => K) M := integrableOn_const measure_Ioc_lt_top.ne
  have ht : ∀ᵐ s ∂M, Tendsto (fun R => rate Y (trim R φ) (trim R ψ) s) atTop (𝓝 (rate Y φ ψ s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact h.rate_limit Y (Ioc_subset_Icc_self hs)
  refine ⟨hk.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm hk hb ht⟩
  filter_upwards [ht,ae_all_iff.mpr hb] with s hs hbound
  exact le_of_tendsto hs.norm (Eventually.of_forall hbound)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {X : Paths.Process Ω}
  {μ : FiniteMeasure ℝ} {J : Mild.Test → Ω → ℝ}

theorem Smooth.dynamic (h : Smooth T φ ψ A) (op : Mild.Operator P X T J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi : ∀ᵐ ω ∂P, X 0 ω = μ) :
    ∀ᵐ ω ∂P, IntegrableOn (rate (fun t => X t ω) φ ψ) (Ioc (0:ℝ) T) volume ∧
      pair (X T ω) (φ T) = pair μ (φ 0) +
        (∫ s in Ioc (0:ℝ) T, rate (fun t => X t ω) φ ψ s) + J (onTime T φ) ω := by
  obtain ⟨C,hC⟩ := h.regular
  obtain ⟨k,hk,hj⟩ := (h.operator_limit op).exists_seq_tendsto_ae
  filter_upwards [hc,hi,hj,ae_all_iff.mpr fun R => op.dynamic (hC R) hc] with ω hy h0 hw he
  obtain ⟨hit,ht⟩ := h.drift hy (fun R => (he R).1)
  have hl := (h.pair_limit (X T ω) (time_mem le_rfl)).comp hk.tendsto_atTop
  have hr := ((h.pair_limit (X 0 ω) (show (0:ℝ) ∈ Icc (0:ℝ) T from ⟨le_rfl,T.val_nonneg⟩)).add
    ht).comp hk.tendsto_atTop
  refine ⟨hit,?_⟩
  rw [← h0]
  exact tendsto_nhds_unique hl ((hr.add hw).congr' (Eventually.of_forall
    (fun n => (he (k n)).2.symm)))

open Unified.Stable
theorem Smooth.original {a : Index} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {u : Paths.Field Ω}
    (h : Smooth T φ ψ A) (hs : LocalSolution D γ μ X u) :
    ∃ I, Compensated D (timeMarkField γ u (onTime T φ)) I ∧
      ∀ᵐ ω ∂P, IntegrableOn (rate (fun t => X t ω) φ ψ) (Ioc (0:ℝ) T) volume ∧
        pair (X T ω) (φ T) = pair μ (φ 0) +
          (∫ s in Ioc (0:ℝ) T, rate (fun t => X t ω) φ ψ s) + I T ω := by
  obtain ⟨J,hJ,hg⟩ := hs.operator T
  obtain ⟨I,hI,hi⟩ := hg _ h.good
  refine ⟨I,hI,?_⟩
  filter_upwards [h.dynamic hJ hs.paths.cadlag hs.paths.initial,hi] with ω hw he
  exact ⟨hw.1,hw.2.trans (by rw [he])⟩

end Unified.Local16.WeakTime
