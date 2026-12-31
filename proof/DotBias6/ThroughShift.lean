import DotBias6.ThroughWhite
open TopologicalSpace Theory05.Walsh Theory05.Levy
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


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}



theorem white_shift_before_through
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) {k : ℝ} (hk : 1 < k) :
    let c : Scheme 2 := .regularized ξ hξ A hI hB hFull
    let Z := pinAt (ratio X Y d) T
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
  obtain ⟨_,hT,hZ,_⟩ := (white_localization_through hx hy ho hd he).1 k hk
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  have hg := (by norm_num : 0 ≤ 1/(2:ℝ)).trans hx.range.1
  have hk' := one_div_pos.mpr (zero_lt_one.trans hk)
  filter_upwards [hZ,current_through hx.data hy.data ho,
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
    change 0 < pinAt (ratio X Y d) T s.toNNReal ω at hpos
    rw [pinAt_eq (ht.trans hrt)] at hpos
    simpa only [zero_mul] using (lt_div_iff₀ hd).mp hpos
  have hz : (upperLeft (fun t w => massDifference X Y w t) (s.toNNReal,ω)).toReal =
      massDifference X Y ω s.toNNReal := by
    have : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs'⟩
    rw [upperLeft_eq hc.isCadlag hs',leftLim_eq_of_tendsto
      ((hc.tendsto _).mono_left nhdsWithin_le_nhds),ENNReal.toReal_ofReal hb0.le]
  filter_upwards [hv (ht.trans hrt)] with y h
  have hn := (regular_gap_bounds (A:=A) (u:=u) (v:=v) (ω:=ω) (s:=s.toNNReal) (y:=y)
    hξ hg hx.range.2.le (show (v _ _ _ : ℝ) ≤ _ from h)).1
  unfold regularGap at hn
  simp only [K,c,whiteDriver,amplitude_regular hg,R,whiteRelative,relative,
    max_eq_left hn,hz,Z,pinAt_eq (ht.trans hrt),ratio,regularGap]
  field_simp <;> ring

theorem white_log_cut_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (pinAt (ratio X Y d) T) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n) :
    let Z := pinAt (ratio X Y d) T
    let R := whiteRelative A ξ γ X Y u v
    let J := stopField σ (whiteShiftField R)
    ∃ (j : PredictableField F J) (f : LocallySquareIntegrable P J),
      ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA,
        log (Z r ω) = localIntegral W j f r ω - realEnergy J r ω / 2 := by
  intro Z R J
  obtain ⟨p,l,hX⟩ := white_driver_identity hx hy hd he
  obtain ⟨_,hT,hZ,_⟩ := (white_localization_through hx hy ho hd he).1 k hk
  obtain ⟨hp,ht⟩ := white_shift_before_through hx hy ho hd he hk
  have ht' (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hY : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, Z r ω = 1 + localIntegral W p l r ω := by
    filter_upwards [hX] with ω h r hr
    have hu : r ≤ T := hr.trans (WithTop.untopA_mono (WithTop.coe_lt_top T |>.ne) (ht' ω))
    unfold Z
    rw [pinAt_eq hu]
    exact h r
  have hs' (ω) : (σ ω).untopA ≤ (whiteCut Z T k ω).untopA :=
    WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)
  have j : PredictableField F J :=
    (show PredictableField F (whiteShiftField R) from measurable_const.mul hp).stopField hσ
  have f : LocallySquareIntegrable P J := fun r =>
    ae_of_all _ fun ω => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (stop_energy_cap _ n hn r ω)
  have hk' := one_div_pos.mpr (zero_lt_one.trans hk)
  have hlo : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 1/k ≤ 1 + localIntegral W p l r ω := by
    filter_upwards [hZ,hY] with ω H g r hr
    exact (H _ (hr.trans (hs' ω))).1.trans_eq (g _ hr)
  refine ⟨j,f,?_⟩
  suffices hh : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, log (1 + localIntegral W p l r ω) =
      localIntegral W j f r ω - realEnergy J r ω / 2 by
    filter_upwards [hh,hY] with ω H g r hr
    exact (congrArg log (g r hr)).trans (H r hr)
  refine LogGrid.log_until W p l j f hσ ht' hk' hlo ?_
  filter_upwards [ht,hY,hlo] with ω H g h
  filter_upwards [(H _ (hs' ω)).2,ae_restrict_mem measurableSet_Ioc] with r hr hmem
  have hr' : r.toNNReal ≤ (σ ω).untopA := Real.toNNReal_le_iff_le_coe.mpr hmem.2
  have hrr := (WithTop.coe_le_coe.mpr hr').trans_eq (cap_time_eq (ht' ω))
  have hpos := hk'.trans_le (h _ hr')
  filter_upwards [hr] with y hy
  unfold Z at g
  unfold J stopField
  rw [if_pos ⟨Real.toNNReal_pos.mpr hmem.1,hrr⟩,hy,g _ hr']
  unfold whiteShiftField R
  field_simp
  <;> ring

#print axioms white_shift_before_through
#print axioms white_log_cut_through
end DotBias6
