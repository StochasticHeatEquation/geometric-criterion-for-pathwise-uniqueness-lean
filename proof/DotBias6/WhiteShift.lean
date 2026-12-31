import DotBias6.WhiteJoint
import Unified.Local16.Relative
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem white_ordered_fields (hx : Paths.WeakData P F 2 μ X u)
    (hy : Paths.WeakData P F 2 ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ y ∂volume,
      v s.toNNReal ω y ≤ u s.toNNReal ω y := by
  filter_upwards [hx.cadlag,hy.cadlag,Measure.ae_ae_of_ae_prod hx.leftDensity,
    Measure.ae_ae_of_ae_prod hy.leftDensity,ho] with ω hX hY hu hv hw
  filter_upwards [hu,hv,ae_restrict_of_ae (Mild.current_eq_left hX),
    ae_restrict_of_ae (Mild.current_eq_left hY)] with s hs hs' h₁ h₂
  have h : Paths.densityMeasure (v s.toNNReal ω) ≤ Paths.densityMeasure (u s.toNNReal ω) := by
    rw [← hs, ← hs', ← h₁, ← h₂]
    exact hw _
  have hm : Measurable (fun y => (v s.toNNReal ω y : ℝ≥0∞)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hy.predictable
    exact (hv'.comp (measurable_prodMk_left (x := (s.toNNReal,ω)))).coe_nnreal_ennreal
  have hle : (fun y => (v s.toNNReal ω y : ℝ≥0∞)) ≤ᵐ[volume]
      (fun y => (u s.toNNReal ω y : ℝ≥0∞)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun B hB _ => ?_
    simpa only [Paths.densityMeasure,withDensity_apply _ hB] using (h B)
  exact hle.mono fun _ h' => ENNReal.coe_le_coe.mp h'


theorem white_relative_pred (ha : MeasurableSet A) (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => relative A ξ γ X Y u v p.1.2 p.1.1 p.2) := by
  have hm := Clock.measurable_mass
  have hz : Adapted F (fun t w => massDifference X Y w t) :=
    fun t => (hm.comp (hx.data.adapted t)).sub (hm.comp (hy.data.adapted t))
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h (w : Paths.Field Ω) (hw : Paths.PredictableField F.predictable w) :
      Measurable (fun p : (ℝ≥0 × Ω) × ℝ => Unified.Couple.shifted A ξ γ p.2 (w p.1.1 p.1.2 p.2)) := by
    have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => w p.1.1 p.1.2 p.2) := hw
    exact (shifted_measurable ha ξ γ).comp
      (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp hv))
  exact (((h u hx.data.predictable).sub (h v hy.data.predictable)).max measurable_const).div
    ((upperLeft_pred hz).ennreal_toReal.comp measurable_fst)


def whiteRelative (A : Set ℝ) (ξ γ : ℝ) (X Y : Paths.Process Ω)
    (u v : Paths.Field Ω) : Theory05.Walsh.Field Ω :=
  fun s ω y => relative A ξ γ X Y u v ω s y

omit m in
theorem amplitude_regular (hg : 0 ≤ γ) (w : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    (SHEClosed.Actual.amplitude (.regularized (α:=2) ξ hξ A hI hB hFull) γ w s ω y : ℝ) =
      Unified.Couple.shifted A ξ γ y (w s ω y) := by
  simp only [SHEClosed.Actual.amplitude,Unified.Couple.shifted,max_eq_right (NNReal.coe_nonneg _)]
  split
  · rename_i h
    rw [Set.indicator_of_mem h,Real.coe_toNNReal _ (sub_nonneg.mpr
      (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (NNReal.coe_nonneg _)) hg))]
  · rename_i h
    rw [Set.indicator_of_notMem h,NNReal.coe_zero]

theorem white_shift_identity
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let c : Scheme 2 := .regularized ξ hξ A hI hB hFull
    let Z := ratio X Y d
    let R := whiteRelative A ξ γ X Y u v
    let K := whiteDriver c γ d u v
    let Q := Bias.law P Z T
    PredictableField F R ∧ (∀ t ω y, 0 ≤ R t ω y) ∧
    ∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ (∀ t ≤ T, b ≤ Z t ω) ∧
      ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ᵐ y ∂volume,
        K s.toNNReal ω y = √2 * Z s.toNNReal ω * R s.toNNReal ω y := by
  intro c Z R K Q
  refine ⟨white_relative_pred hI.measurableSet hx hy,fun t ω y => relative_nonneg _ _ _,?_⟩
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  have hg := (by norm_num : 0 ≤ 1/(2:ℝ)).trans hx.range.1
  filter_upwards [(white_mass_bias hx hy ho hd he T).2.1,
    (white_ordered_fields hx.data hy.data ho).filter_mono hac.ae_le,
    (hx.data.gaussian rfl).filter_mono hac.ae_le,(hy.data.gaussian rfl).filter_mono hac.ae_le]
    with ω hw hu hx' hy'
  obtain ⟨b,hb,hb'⟩ := hw
  refine ⟨b/d,div_pos hb hd,fun t ht => div_le_div_of_nonneg_right (hb' t ht).1 hd.le,?_⟩
  have hc : Continuous (massDifference X Y ω) := (hm.comp hx').sub (hm.comp hy')
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono_set _ (show Ioc (0:ℝ) T ⊆ Ioi 0 from Ioc_subset_Ioi_self)) hu]
      with s hs hv
  have hs' : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
  have ht : s.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hs.1.le]
    exact hs.2
  have hb0 := hb.trans_le (hb' _ ht).1
  have hz : (upperLeft (fun t w => massDifference X Y w t) (s.toNNReal,ω)).toReal =
      massDifference X Y ω s.toNNReal := by
    have : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs'⟩
    rw [upperLeft_eq hc.isCadlag hs',leftLim_eq_of_tendsto
      ((hc.tendsto _).mono_left nhdsWithin_le_nhds),ENNReal.toReal_ofReal hb0.le]
  filter_upwards [hv] with y h
  have hn := (regular_gap_bounds (A:=A) (u:=u) (v:=v) (ω:=ω) (s:=s.toNNReal) (y:=y)
    hξ hg hx.range.2.le (show (v _ _ _ : ℝ) ≤ _ from h)).1
  unfold regularGap at hn
  simp only [K,c,whiteDriver,amplitude_regular hg,R,whiteRelative,relative,
    max_eq_left hn,hz,Z,ratio,regularGap]
  field_simp <;> ring

#check @white_shift_identity
#print axioms white_shift_identity
end DotBias6
