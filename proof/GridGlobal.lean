import GridNonlinear
import CellContinuum

/-! Simultaneous non-explosion. Glue the finite horizon realizations on
one event, then read one local integral of the resulting predictable X. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ} {T S ξ γ : ℝ}
    {X J : ℝ≥0 → Ω → sites n → ℝ}

omit [F.IsComplete P] in
theorem shrink_site (h : SiteEquation W μ T ξ γ X J) (hs : S ≤ T) :
    SiteEquation W μ S ξ γ X J :=
  ⟨h.adapted,h.cont,h.integral,h.equation.mono fun _ e t ht => e t ⟨ht.1,ht.2.trans hs⟩⟩

def horizon (k : ℕ) : ℝ := (k:ℝ) + 1

theorem horizon_pos (k : ℕ) : 0 < horizon k := by unfold horizon; positivity

theorem horizon_cofinal (t : ℝ≥0) : ∃ k, t < (horizon k).toNNReal := by
  obtain ⟨k,hk⟩ := exists_nat_gt (t:ℝ)
  exact ⟨k,NNReal.coe_lt_coe.mp (hk.trans_le ((le_add_of_nonneg_right zero_le_one).trans
    (Real.le_coe_toNNReal (horizon k))))⟩

theorem consistent_sites (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {Y K : ℕ → ℝ≥0 → Ω → sites n → ℝ}
    (d : ∀ k, SiteEquation W μ (horizon k) ξ γ (Y k) (K k)) :
    ∃ X : ℝ≥0 → Ω → sites n → ℝ, (∀ i, Adapted F (fun t ω => X t ω i)) ∧
      (∀ ω i, Continuous (fun t => X t ω i)) ∧
      ∀ᵐ ω ∂P, ∀ k, ∀ t ≤ (horizon k).toNNReal, X t ω = Y k t ω := by
  classical
  have he (k l : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (min (horizon k) (horizon l)).toNNReal,
      Y k t ω = Y l t ω :=
    site_pathwise_unique hn (le_min (horizon_pos k).le (horizon_pos l).le) hξ hg hg'
      (shrink_site (d k) (min_le_left _ _)) (shrink_site (d l) (min_le_right _ _))
  let good := fun ω => ∀ k l, ∀ t ≤ (min (horizon k) (horizon l)).toNNReal,
    Y k t ω = Y l t ω
  have hgood : ∀ᵐ ω ∂P, good ω := ae_all_iff.mpr fun k => ae_all_iff.mpr (he k)
  choose r hr using horizon_cofinal
  let X := fun t ω => if good ω then Y (r t) t ω else 0
  have hX {ω} (hw : good ω) (k) (t) (ht : t ≤ (horizon k).toNNReal) :
      X t ω = Y k t ω := by
    simp only [X,ite_eq_left hw]
    apply hw
    rcases le_total (horizon (r t)) (horizon k) with h|h
    · rw [min_eq_left h]
      exact (hr t).le
    · rw [min_eq_right h]
      exact ht
  refine ⟨X,?_,?_,hgood.mono fun _ hw => hX hw⟩
  · intro i t A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((d (r t)).adapted i t hA)
    filter_upwards [hgood] with ω hw
    exact show X t ω i ∈ A ↔ Y (r t) t ω i ∈ A from by rw [hX hw _ _ (hr t).le]
  · intro ω i
    by_cases hw : good ω
    · apply continuous_iff_continuousAt.mpr
      intro t
      apply ((d (r t)).cont ω i).continuousAt.congr
      filter_upwards [gt_mem_nhds (hr t)] with s hs
      exact congrFun (hX hw (r t) s hs.le).symm i
    · simp [X,hw,continuous_const]

theorem global_exists (W : WhiteNoise P F) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ X J : ℝ≥0 → Ω → sites n → ℝ, ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J := by
  choose Y K L d a b using fun k =>
    local_realization W μ hn (horizon_pos k) hξ hg hg'
  obtain ⟨X,ad,cc,he⟩ := consistent_sites hn hξ hg hg' d
  have p (j) := continuous_pred (ad j) (fun ω => cc ω j)
  have l (j) := site_local (P := P) (ξ := ξ) hg p cc j
  let J := fun t ω j => localIntegral W (site_pred p j) (l j) t ω
  have eq (k) : SiteEquation W μ (horizon k) ξ γ X J := by
    have eb : burn (horizon k) ξ γ (cellField (Y k)) =ᵐ[planeNoise P]
        burn (horizon k) ξ γ (cellField X) := by
      have hs : ∀ᵐ z ∂planeNoise P, ∀ t ≤ (horizon k).toNNReal, X t z.2.1 = Y k t z.2.1 :=
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_fst.ae (he.mono fun _ h => h k))
      filter_upwards [hs] with z hz
      by_cases h : z.1 ∈ Ioo 0 (horizon k)
      · simp only [burn,frame_value,ite_eq_left h,cellField,hz _ (Real.toNNReal_mono h.2.le)]
      · simp [burn,frame_value,h]
    have du := (a k).congr eb
    have mu := (b k).ae_eq eb
    have hu := ae_all_iff.mpr fun j => unstop_site hn (horizon_pos k).le du mu j
      (site_pred p j) (l j)
    refine ⟨ad,cc,fun j => (localIntegral_spec W _ (l j)).1,?_⟩
    filter_upwards [he,hu] with ω hw hw'
    intro t ht j
    have h := (a k).full ω (horizon k).toNNReal t.toNNReal (Real.toNNReal_mono ht.2) j
    dsimp only at h
    rw [hw' j _ (Real.toNNReal_mono ht.2)] at h
    simp only [heatDrift,Pi.zero_apply,add_zero,Real.coe_toNNReal _ ht.1] at h
    rw [hw k _ (Real.toNNReal_mono ht.2),h]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    dsimp only
    rw [hw k _ (Real.toNNReal_mono (hs.2.trans ht.2))]
  refine ⟨X,J,fun T ht => ?_⟩
  obtain ⟨k,hk⟩ := horizon_cofinal T.toNNReal
  have h := NNReal.coe_le_coe.mpr hk.le
  rw [Real.coe_toNNReal _ ht,Real.coe_toNNReal _ (horizon_pos _).le] at h
  exact shrink_site (eq k) h

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.consistent_sites
#print axioms Unified.Theory12.DC30.consistent_sites
#check Unified.Theory12.DC30.global_exists
#print axioms Unified.Theory12.DC30.global_exists
