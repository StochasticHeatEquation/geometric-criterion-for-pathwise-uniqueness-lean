import Unified.Local17.HeatProbe
import Unified.Local17.NormalizedResolventBounds

/-! Extraction directly on the physical state space by finite test covers.
The pointwise product need not be sequentially compact. Its cluster point
and the finite covers suffice to select a sequence in the weighted norm. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def finiteOsc (f : ℕ → State → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε → ∃ s : Set State, s.Finite ∧
    ∀ μ ∈ box Y Z L, ∃ ν ∈ s, ∀ n, |f n μ - f n ν| ≤ ε

theorem finite_extraction {f : ℕ → State → ℝ}
    (bd : ∀ n μ, |f n μ| ≤ V μ) (osc : finiteOsc f)
    (tail : RelativeDecay Y Z (fun n μ => |f n μ|)) :
    ∃ (φ : ℕ → ℕ) (F : State → ℝ), StrictMono φ ∧ WeightedLimit V (f ∘ φ) F := by
  have cp := isCompact_univ_pi (fun μ => isCompact_Icc (a := -V μ) (b := V μ))
  obtain ⟨F, _, cl⟩ := cp.exists_mapClusterPt_of_frequently (f := f) (l := atTop)
    (Eventually.frequently (.of_forall fun n μ _ => abs_le.mp (bd n μ)))
  have near (ε : ℝ) (he : 0 < ε) :
      ∃ᶠ n in atTop, ∀ μ, |f n μ - F μ| ≤ ε * V μ := by
    obtain ⟨L, hl, outside⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (tail (ε/2) (half_pos he))).exists
    obtain ⟨c,hc,low⟩ := weight_box_lower yp zn narrow_le hl (by norm_num : (0:ℝ) ≤ 1/4) 8
    let δ := ε*c/3
    have dp : 0 < δ := by unfold δ; positivity
    obtain ⟨s,fs,cover⟩ := osc L hl δ dp
    have nb : ∀ᶠ g : State → ℝ in 𝓝 F, ∀ ν ∈ s, |g ν - F ν| < δ := by
      apply (eventually_all_finite fs).mpr
      intro ν _
      exact ((continuous_apply ν).sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using dp))
    refine (mapClusterPt_iff_frequently.mp cl {g | ∀ ν ∈ s, |g ν - F ν| < δ} nb).mono ?_
    intro n hn μ
    by_cases h : μ ∈ box Y Z L
    · obtain ⟨ν,hν,d⟩ := cover μ h
      have e : |F μ - F ν| ≤ δ :=
        (isClosed_le ((continuous_apply μ).sub (continuous_apply ν)).abs
          continuous_const).mem_of_mapClusterPt cl (.of_forall d)
      have hν' : |f n ν - F ν| < δ := hn ν hν
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (low μ h) he.le)
      have u := abs_sub_le (f n μ) (f n ν) (F μ)
      have v := abs_sub_le (f n ν) (F ν) (F μ)
      rw [abs_sub_comm (F ν)] at v
      unfold δ at *
      linarith [d n]
    · have e : |F μ| ≤ ε/2 * V μ :=
        (isClosed_le (continuous_apply μ).abs continuous_const).mem_of_mapClusterPt cl
          (.of_forall fun i => outside i μ h)
      exact (abs_sub _ _).trans ((add_le_add (outside n μ h) e).trans_eq (by unfold V; ring))
  obtain ⟨φ,hφ,h⟩ := extraction_forall_of_frequently
    (fun n : ℕ => near (1/((n:ℝ)+1)) (by positivity))
  refine ⟨φ,F,hφ,fun ε he => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn
  exact fun μ => (h n μ).trans (mul_le_mul_of_nonneg_right (le_of_lt hn)
    (weight_pos yp zn (1/4) 8 μ).le)

end Unified.Local17.Physical
