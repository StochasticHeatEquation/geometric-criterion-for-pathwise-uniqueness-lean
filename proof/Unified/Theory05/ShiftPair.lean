import Unified.Theory05.ShiftError

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Shift
variable {Q : Measure Ω} {H K : Field Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

variable {J : ℕ → Field Ω}

omit m in
theorem inner_cov (t : ℝ≥0) (ω : Ω) (h : MemLp (readAt H ω) 2 (slab t))
    (k : MemLp (readAt K ω) 2 (slab t)) :
    inner ℝ (h.toLp _) (k.toLp _) = cov H K t ω := by
  rw [L2.inner_def,cov]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,k.coeFn_toLp] with z hh hk
  simp [hh,hk,mul_comm]

theorem pair_limit (t : ℝ≥0) (ω : Ω) (pj : ∀ n, PredictableField F (J n))
    (ph : PredictableField F H)
    (hj : ∀ n, MemLp (readAt (J n) ω) 2 (slab t)) (hh : MemLp (readAt H ω) 2 (slab t))
    (hk : MemLp (readAt K ω) 2 (slab t))
    (he : Tendsto (fun n => energy (J n - H) t ω) atTop (𝓝 0)) :
    Tendsto (fun n => cov (J n) K t ω) atTop (𝓝 (cov H K t ω)) := by
  have hd (n) : energy (J n - H) t ω = ‖(hj n).toLp _ - hh.toLp _‖ ^ 2 := by
    rw [energy_eq (sub_pred (pj n) ph),← MemLp.toLp_sub,Noise.toLp_sq]
    rfl
  have hl : Tendsto (fun n => (hj n).toLp _) atTop (𝓝 (hh.toLp _)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hg := he.sqrt
    simp only [hd,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hg
    simpa only [dist_eq_norm] using hg
  have hi := hl.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hk.toLp _))
  simpa only [inner_cov t ω] using hi

omit [IsProbabilityMeasure P] in
theorem integrable_paths (ph : PredictableField F H) (pk : PredictableField F K)
    (lh : LocallySquareIntegrable P H) (lk : LocallySquareIntegrable P K) :
    ∀ᵐ ω ∂P, ∀ t, Integrable (fun z => readAt H ω z * readAt K ω z) (slab t) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => lh n,ae_all_iff.mpr fun n : ℕ => lk n]
    with ω hh hk t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ((read_two ph t ω).mpr (ne_top_of_le_ne_top (hh n) (pathEnergy_mono H ω hn.le))).integrable_mul
    ((read_two pk t ω).mpr (ne_top_of_le_ne_top (hk n) (pathEnergy_mono K ω hn.le)))

variable (W : WhiteNoise P F) (V : WhiteNoise Q F)

theorem global_shift (hQ : Q ≪ P) (hv : V.value = Noise.value W K)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (ph : PredictableField F H) (lh : LocallySquareIntegrable P H)
    (gp : Global P H) (gq : Global Q H) (ga : Global (avg P Q) H) (t : ℝ≥0) :
    ⇑(integralUpTo V ph gq t) =ᵐ[Q] fun ω => integralUpTo W ph gp t ω - cov H K t ω := by
  obtain ⟨J,hj,hp,hq⟩ := together ph ga
  have hstep := fun n => valid_step W V pk lk hQ hv (hj n)
  unfold Valid at hstep
  choose pj gj kj hr he using hstep
  have hw := transfer hQ (fun n => Lp.aestronglyMeasurable (integralUpTo W (pj n) (gj n) t))
    (integrals W hp pj ph gj gp t)
  have hnoise := integrals V hq pj ph kj gq t
  have henergy := errors hp pj ph gj gp t
  obtain ⟨a,ha,hA⟩ := hw.exists_seq_tendsto_ae
  obtain ⟨b,hb,hB⟩ := (hnoise.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨c,mc,hC⟩ := ((henergy.comp ha.tendsto_atTop).comp hb.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hA,hB,hC.filter_mono hQ.ae_le,(lh t).filter_mono hQ.ae_le,
    (lk t).filter_mono hQ.ae_le,ae_all_iff.mpr fun n => he n t] with ω hw' hv' herr h1 h2 hh
  let j := fun n => a (b (c n))
  have hd := pair_limit (J := fun n => J (j n)) t ω (fun n => pj (j n)) ph
    (fun n => hr (j n) t ω) ((read_two ph t ω).mpr h1) ((read_two pk t ω).mpr h2) herr
  apply tendsto_nhds_unique (hv'.comp mc.tendsto_atTop)
  apply (((hw'.comp hb.tendsto_atTop).comp mc.tendsto_atTop).sub hd).congr
  exact fun n => (hh (j n)).symm

#print axioms global_shift
end Shift
end Theory05.Walsh
