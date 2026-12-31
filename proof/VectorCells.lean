import OccupyWhite

/-! Every deterministic nonnegative cell vector occurs as the literal
seed of a finite measure carried on grid anchors. The upper and lower
vectors are coupled by using the sum measure on the very same W. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12.DC30
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

def sitesMeasure (b : sites n → ℝ) : Measure ℝ :=
  Measure.sum (fun i => ENNReal.ofReal (b i) • Measure.dirac (anchor i))

theorem sites_finite (b : sites n → ℝ) : IsFiniteMeasure (sitesMeasure b) := by
  constructor
  rw [sitesMeasure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  simp

theorem sites_read (hn : 0 < n) {b : sites n → ℝ} (hb : ∀ i, 0 ≤ b i) (i : sites n) :
    (sitesMeasure b).real (tile n i.val) = b i := by
  classical
  have hm : MeasurableSet (tile n i.val) := measurableSet_Ico
  have hp (j : sites n) : anchor j ∈ tile n i.val ↔ j = i := by
    rw [tile_iff hn,anchor_cell hn,Subtype.val_inj]
  rw [measureReal_def,sitesMeasure,Measure.sum_apply _ hm,tsum_fintype,
    Finset.sum_eq_single i]
  · simp [Measure.dirac_apply' _ hm,hp,ENNReal.toReal_ofReal (hb i)]
  · intro j _ h
    simp [Measure.dirac_apply' _ hm,hp,h]
  · simp

theorem seeded_vector (hn : 0 < n) {x : sites n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ μ : FiniteMeasure ℝ, seed n μ = x := by
  let b := fun i => x i * (1/(n:ℝ))
  have hb (i) : 0 ≤ b i := mul_nonneg (hx i) (by positivity)
  refine ⟨⟨sitesMeasure b,sites_finite b⟩,?_⟩
  funext i
  change (sitesMeasure b).real (tile n i.val) / (1/n) = x i
  rw [sites_read hn hb]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem white_from_vector (W : WhiteNoise P F)
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {x : sites n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ (μ : FiniteMeasure ℝ) (X J : ℝ≥0 → Ω → sites n → ℝ),
      seed n μ = x ∧
      (∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J) ∧
      (∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ X t ω i) ∧
      ∀ T : ℝ, 0 < T →
        Theory13.DC30.Law P (sites n) T (Theory13.DC30.cells X) ∧
        Theory13.DC30.Occupied P (sites n) T (Theory13.DC30.cells X) ∧
        ∀ᵐ ω ∂P, Theory13.DC30.cells X 0 ω = zeroOutside (sites n) x := by
  obtain ⟨μ,he⟩ := seeded_vector hn hx
  obtain ⟨X,J,d⟩ := global_exists W μ hn hξ hg hg'
  refine ⟨μ,X,J,he,d,?_,?_⟩
  · have h (k) := site_nonneg hn (horizon_pos k).le hξ hg hg' (d _ (horizon_pos k).le)
    filter_upwards [ae_all_iff.mpr h] with ω hw t
    obtain ⟨k,hk⟩ := horizon_cofinal t
    exact hw k t hk.le
  · intro T ht
    rw [← he]
    exact Theory13.DC30.white_cell_data hn ht hξ hg hg' (d T ht.le)

theorem white_pair (W : WhiteNoise P F)
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {b c : sites n → ℝ} (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    ∃ (X Y J K : ℝ≥0 → Ω → sites n → ℝ),
      (∀ t : ℝ, 0 ≤ t → SiteEquation W (sitesMeasure b + sitesMeasure c) t ξ γ X J) ∧
      (∀ t : ℝ, 0 ≤ t → SiteEquation W (sitesMeasure b) t ξ γ Y K) ∧
      (∀ i, seed n (sitesMeasure b + sitesMeasure c) i = (b i+c i)/(1/n) ∧
        seed n (sitesMeasure b) i = b i/(1/n)) ∧
      (∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Y t ω i ∧ Y t ω i ≤ X t ω i) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ g : sites n → ℝ,
        Integrable (fun ω => meshDiff g (X t.toNNReal ω) (Y t.toNNReal ω)) P ∧
        (∫ ω, meshDiff g (X t.toNNReal ω) (Y t.toNNReal ω) ∂P) = massPair t c g := by
  have := sites_finite b
  have := sites_finite c
  obtain ⟨X,J,hx⟩ := global_exists W (sitesMeasure b + sitesMeasure c) hn hξ hg hg'
  obtain ⟨Y,K,hy⟩ := global_exists W (sitesMeasure b) hn hξ hg hg'
  have hs (i : sites n) : seed n (sitesMeasure b + sitesMeasure c) i = (b i+c i)/(1/n) ∧
      seed n (sitesMeasure b) i = b i/(1/n) := by
    unfold seed
    rw [measureReal_add_apply,sites_read hn hb,sites_read hn hc]
    exact ⟨rfl,rfl⟩
  refine ⟨X,Y,J,K,hx,hy,hs,?_,?_⟩
  · have hu (i) : seed n (sitesMeasure b) i ≤ seed n (sitesMeasure b + sitesMeasure c) i := by
      rw [(hs i).1,(hs i).2]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (hc i)) (by positivity)
    have h (k) := (site_nonneg hn (horizon_pos k).le hξ hg hg' (hy _ (horizon_pos k).le)).and
      (site_order hn (horizon_pos k).le hξ hg hg' (hy _ (horizon_pos k).le)
        (hx _ (horizon_pos k).le) hu)
    filter_upwards [ae_all_iff.mpr h] with ω hw t i
    obtain ⟨k,hk⟩ := horizon_cofinal t
    exact ⟨(hw k).1 t hk.le i,(hw k).2 t hk.le i⟩
  · intro t ht g
    obtain ⟨M,hm,_⟩ := (given_reads hn ht hξ hg hg' (hx t ht)).2.2
    obtain ⟨N,hk,_⟩ := (given_reads hn ht hξ hg hg' (hy t ht)).2.2
    simpa only [sites_read hn hc] using diff_mean hn hm hk (t := t) ⟨ht,le_rfl⟩ g

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.sites_read
#print axioms Unified.Theory12.DC30.sites_read
#check Unified.Theory12.DC30.seeded_vector
#print axioms Unified.Theory12.DC30.seeded_vector
#check Unified.Theory12.DC30.white_from_vector
#print axioms Unified.Theory12.DC30.white_from_vector
#check Unified.Theory12.DC30.white_pair
#print axioms Unified.Theory12.DC30.white_pair
