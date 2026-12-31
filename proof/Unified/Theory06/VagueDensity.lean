import Unified.Theory06.VagueLevels

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped Topology
namespace Unified.Theory06.Vague

def density (u : ℝ → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (u x))

def positiveL1loc (u : ℝ → ℝ) :=
  LocallyIntegrable u volume ∧ 0 ≤ᵐ[volume] u

def localL1 (s : ℕ → ℝ → ℝ) (u : ℝ → ℝ) :=
  ∀ k : ℕ, Tendsto (fun n => ∫ x in Icc (-(k:ℝ)) k, |s n x - u x|) atTop (𝓝 0)

theorem density_finite {u : ℝ → ℝ} (h : positiveL1loc u) :
    IsLocallyFiniteMeasure (density u) := by
  have : IsFiniteMeasureOnCompacts (density u) := by
    constructor
    intro K hK
    rw [density,withDensity_apply _ hK.measurableSet]
    exact (hasFiniteIntegral_iff_ofReal (ae_restrict_of_ae h.2)).mp
      (h.1.integrableOn_isCompact hK).hasFiniteIntegral
  infer_instance

theorem density_test {u : ℝ → ℝ} (h : positiveL1loc u) (g : Test) :
    (∫ x, g x ∂density u) = ∫ x, u x * g x := by
  rw [density,integral_withDensity_eq_integral_toReal_smul₀
    h.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.2] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem density_dist {u v : ℝ → ℝ} (a : positiveL1loc u) (b : positiveL1loc v)
    (g : Test) {k : ℕ} (h : ∀ x ∉ Icc (-(k:ℝ)) k, g x = 0)
    {B : ℝ} (bound : ∀ x ∈ Icc (-(k:ℝ)) k, |g x| ≤ B) :
    dist (∫ x, g x ∂density u) (∫ x, g x ∂density v) ≤
      (∫ x in Icc (-(k:ℝ)) k, |u x-v x|) * B := by
  have i : Integrable (fun x => u x * g x) volume :=
    a.1.integrable_smul_right_of_hasCompactSupport g.continuous g.hasCompactSupport
  have j : Integrable (fun x => v x * g x) volume :=
    b.1.integrable_smul_right_of_hasCompactSupport g.continuous g.hasCompactSupport
  let S := Icc (-(k:ℝ)) k
  have e : ∀ x ∉ S, u x*g x-v x*g x = 0 := fun x hx => by simp [h x hx]
  have p : Integrable u (volume.restrict S) := a.1.integrableOn_isCompact isCompact_Icc
  have q : Integrable v (volume.restrict S) := b.1.integrableOn_isCompact isCompact_Icc
  rw [density_test a,density_test b,dist_eq_norm,← integral_sub i j,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero e,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae (i.sub j).restrict.norm ((p.sub q).abs.mul_const _) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet S from measurableSet_Icc)]
    with x hx
  simp only [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound x hx) (abs_nonneg _)

theorem local_vague {s : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (a : ∀ n, positiveL1loc (s n))
    (b : positiveL1loc u) (h : localL1 s u) : realVague (fun n => density (s n)) (density u) := by
  intro g
  obtain ⟨k,hk⟩ := compactBox g
  obtain ⟨B,p⟩ := (isCompact_Icc (a := -(k:ℝ)) (b := k)).image g.continuous.abs |>.bddAbove
  have t : Tendsto (fun n => (∫ x in Icc (-(k:ℝ)) k, |s n x-u x|) * B) atTop (𝓝 0) :=
    by simpa using (h k).mul_const B
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [t.eventually (gt_mem_nhds he)] with n hn
  exact (density_dist (a n) b g hk (fun _ hx => p (mem_image_of_mem _ hx))).trans_lt hn

/-- First weight inequality in the candidate, for one realized cut density. -/
theorem cut_weight {s : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (a : ∀ n, positiveL1loc (s n))
    (b : positiveL1loc u) (h : localL1 s u) {ν : ℕ → State}
    (idn : ∀ n, (ν n : Measure ℝ) = density (s n)) {L : ℝ}
    (t : Tendsto (fun n => Y (ν n)) atTop (𝓝 L)) : withinY (density u) L := by
  have := density_finite b
  have v : realVague (fun n => (ν n : Measure ℝ)) (density u) := by
    simp_rw [idn]
    exact local_vague a b h
  exact vague_Y (fun _ => inferInstance) v (fun n => moment_int (ν n) (by norm_num))
    (fun n => le_refl (Y (ν n))) t

end Unified.Theory06.Vague
