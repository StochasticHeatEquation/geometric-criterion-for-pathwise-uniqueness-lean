import DotBias6.WhiteClock
import DotBias6.WhiteWindow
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


theorem white_shift_before
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) {k : ℝ} (hk : 1 < k) :
    let c : Scheme 2 := .regularized ξ hξ A hI hB hFull
    let Z := ratio X Y d
    let R := whiteRelative A ξ γ X Y u v
    let K := whiteDriver c γ d u v
    let τ := whiteCut Z T k
    PredictableField F R ∧
    ∀ᵐ ω ∂P, ∀ r ≤ (τ ω).untopA,
      pathEnergy R r ω ≠ ∞ ∧
      ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) r), ∀ᵐ y ∂volume,
        K s.toNNReal ω y = √2 * Z s.toNNReal ω * R s.toNNReal ω y := by
  intro c Z R K τ
  refine ⟨white_relative_pred hI.measurableSet hx hy,?_⟩
  obtain ⟨p,l,_⟩ := white_driver_identity hx hy hd he
  obtain ⟨_,hT,hZ,_⟩ := (white_localization hx hy ho hd he T).1 k hk
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  have hg := (by norm_num : 0 ≤ 1/(2:ℝ)).trans hx.range.1
  have hk' := one_div_pos.mpr (zero_lt_one.trans hk)
  filter_upwards [hZ,white_ordered_fields hx.data hy.data ho,
    hx.data.gaussian rfl,hy.data.gaussian rfl,l T]
    with ω hz' hu hx' hy' hf r hr
  have hrt : r ≤ T := hr.trans (by
    exact WithTop.untopA_mono (WithTop.coe_lt_top T |>.ne) (hT ω))
  have hb' : ∀ t ≤ r, 1/k ≤ Z t ω := fun t ht => (hz' t (ht.trans hr)).1
  suffices h : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) r), ∀ᵐ y ∂volume,
        K s.toNNReal ω y = √2 * Z s.toNNReal ω * R s.toNNReal ω y by
    have hK : pathEnergy K r ω ≠ ∞ := ne_top_of_le_ne_top hf
      (lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hrt)))
    exact ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
      (energy_dominated hk' hb' (fun _ _ _ => relative_nonneg _ _ _) h), h⟩
  have hc : Continuous (massDifference X Y ω) := (hm.comp hx').sub (hm.comp hy')
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono_set _ (show Ioc (0:ℝ) r ⊆ Ioi 0 from Ioc_subset_Ioi_self)) hu]
      with s hs hv
  have hs' : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
  have ht : s.toNNReal ≤ r := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hs.1.le]
    exact hs.2
  have hb0 : 0 < massDifference X Y ω s.toNNReal := by
    have hpos := hk'.trans_le (hb' _ ht)
    simpa only [zero_mul] using (lt_div_iff₀ hd).mp hpos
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

#print axioms white_shift_before
end DotBias6
