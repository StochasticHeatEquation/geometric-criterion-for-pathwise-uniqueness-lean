import DotBias6.PrefixWindow
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Local17.ShortRestart Unified.Couple Unified.Stable
open Unified.Conv SHEUnified.Group11
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {a q γ B ξ : ℝ} {K : ℝ≥0∞}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {A : Set ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M N : ℝ≥0 → Ω → Conv.Space}
    {α : Stable.Index}

section
open SHEClosed.Weighted SHEUnified.Group11.WeakCut

theorem cut_slices_on_window (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s ≤ T, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), s.toNNReal ≤ T →
    (∀ᵐ y ∂volume, v s.toNNReal ω y ≤ u s.toNNReal ω y) ∧
    (∫⁻ y, d u v ω (s,y)) = ENNReal.ofReal (massDifference X Y ω s.toNNReal) := by
  filter_upwards [hx.cadlag,hy.cadlag,Measure.ae_ae_of_ae_prod hx.leftDensity,
    Measure.ae_ae_of_ae_prod hy.leftDensity,ho] with ω hX hY hu hv hw
  filter_upwards [hu,hv,ae_restrict_of_ae (Mild.current_eq_left hX),
    ae_restrict_of_ae (Mild.current_eq_left hY)] with s hs hs' h₁ h₂ ht
  have ex : (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω) :=
    (congrArg FiniteMeasure.toMeasure h₁).trans hs
  have ey : (Y s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (v s.toNNReal ω) :=
    (congrArg FiniteMeasure.toMeasure h₂).trans hs'
  have h : Paths.densityMeasure (v s.toNNReal ω) ≤ Paths.densityMeasure (u s.toNNReal ω) := by
    rw [← ex,← ey]
    exact hw _ ht
  have hm : Measurable (fun y => (v s.toNNReal ω y : ℝ≥0∞)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hy.predictable
    exact (hv'.comp (measurable_prodMk_left (x:=(s.toNNReal,ω)))).coe_nnreal_ennreal
  have hle : (fun y => (v s.toNNReal ω y : ℝ≥0∞)) ≤ᵐ[volume]
      (fun y => (u s.toNNReal ω y : ℝ≥0∞)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun E hE _ => ?_
    simpa only [Paths.densityMeasure,withDensity_apply _ hE] using h E
  have idU : (∫⁻ y, (u s.toNNReal ω y : ℝ≥0∞)) = ((X s.toNNReal ω).mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass,ex,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have idV : (∫⁻ y, (v s.toNNReal ω y : ℝ≥0∞)) = ((Y s.toNNReal ω).mass : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass,ey,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  refine ⟨hle.mono fun _ h' => ENNReal.coe_le_coe.mp h',?_⟩
  simp only [d,massDifference,ENNReal.ofReal_sub _ (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]
  rw [lintegral_sub hm (by rw [idV]; exact ENNReal.coe_ne_top) hle,idU,idV]

end

open SHEUnified.Group11.WeakCutActual

theorem cut_shape_on_window (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s ≤ T, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ))
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (r : ℝ≥0) (A : Set ℝ) :
    ∀ᵐ ω ∂P, Pair.Shape γ r T (WeakCutActual.H A ξ γ u v) (WeakCutActual.mass X Y) (WeakCut.d u v) ω := by
  filter_upwards [cut_slices_on_window hx hy ho] with ω hw
  refine ⟨WeakCut.d_meas hx.predictable hy.predictable ω,?_⟩
  have hs : Ioc (r:ℝ) (T:ℝ) ⊆ Ioi (0:ℝ) := fun _ h => r.2.trans_lt h.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hw,ae_restrict_mem measurableSet_Ioc] with s h₀ hr
  have h := h₀ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  refine ⟨h.2.le,?_⟩
  filter_upwards [h.1] with y hy'
  rw [Real.eNorm_eq_ofReal_abs]
  exact WeakCut.gap hξ hg hg' hy'


variable [IsProbabilityMeasure P]

theorem cut_transfer_on_window (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hq : 1 < q) (hK : K ≠ ∞) (hr : r ≤ 2) (hξ : 0 < ξ)
    (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s ≤ 2, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ))
    (hf : ∀ᵐ ω ∂P, Tail.clock a r 2 (WeakCutActual.H A ξ γ u v) ω ≠ ∞)
    (hj : ∀ᵐ ω ∂P, ∀ t ∈ Icc r (2:ℝ≥0),
      J t ω = massDifference X Y ω t - massDifference X Y ω r)
    (hm : ∀ᵐ ω ∂P, Local17.Short.Restarted r 2 X u M ω)
    (hn : ∀ᵐ ω ∂P, Local17.Short.Restarted r 2 Y v N ω)
    (h : Pair.Maximal P F a q r 2 (WeakCutActual.H A ξ γ u v) J (fun s ω => M s ω - N s ω) K)
    (B : ℝ) :
    ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) ω ≤ bound a γ q B K := by
  have hc : MeasurableSet[F r] (WeakCut.cap X Y r B) :=
    measurableSet_le ((Clock.measurable_mass.comp (hx.adapted r)).sub
      (Clock.measurable_mass.comp (hy.adapted r))) measurable_const
  have hγ := (one_div_pos.mpr (zero_lt_one.trans ha)).le.trans hg
  have hd := cut_shape_on_window hx hy ho hξ hγ hg'.le r A
  exact transfer_on_cap ha ha' hg hg' hq hK hr hc (ho.mono fun _ hw => hw r hr)
    hd hf hj hm hn h


variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F} {D : MarkedPRM α P F}

theorem jump_cut_moment_on_window (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hq : 1 < q) (hqa : q < α.val)
    (hr : r ≤ 2) (hA : Bornology.IsBounded A) (hm : MeasurableSet A) (hξ : 0 < ξ)
    (hx : L28Jump D (shifted A ξ γ) μ X u)
    (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ 2, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (B : ℝ) (_hB : 1 ≤ B) :
    let L := bound α.val γ q B (Pair.jumpK α q)
    L ≠ ∞ ∧ ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) ω ≤ L := by
  have ha := zero_lt_one.trans α.property.1
  have hn := positive A hξ ((one_div_pos.mpr ha).le.trans hg) hg'.le
  have p := pred hm hx.paths.predictable hy.paths.predictable ξ γ
  have hf : ∀ᵐ ω ∂P, Tail.clock α.val r 2 (WeakCutActual.H A ξ γ u v) ω ≠ ∞ := by
    filter_upwards [gap_clock_l28 hA hx hy] with ω hw
    rw [← amplitudeClock_eq]
    exact ne_top_of_le_ne_top (hw 2).ne (lintegral_mono_set (Ioc_subset_Ioc bot_le le_rfl))
  obtain ⟨M,hM,em⟩ := jump_restart hm hn hx r 2
  obtain ⟨N,hN,en⟩ := jump_restart hm hn hy r 2
  obtain ⟨J,hJ,ej⟩ := jump_mass hA hx hy r 2
  have hK : Pair.jumpK α q ≠ ∞ := ENNReal.ofReal_ne_top
  exact ⟨bound_ne α.property.1 α.property.2.le hg hg' (zero_lt_one.trans hq) B hK,
    cut_transfer_on_window α.property.1 α.property.2.le hg hg' hq hK hr hξ hx.paths hy.paths ho hf ej em en
      (Pair.jump_maximal hq.le hqa p hf hJ (jump_sub hn hM hN)) B⟩


theorem white_cut_moment_on_window (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hq : 1 < q) (_hqa : q < 2)
    (hr : r ≤ 2) (hA : A = univ) (hm : MeasurableSet A) (hξ : 0 < ξ)
    (hx : WeakCutWhite W (shifted A ξ γ) μ X u)
    (hy : WeakCutWhite W (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ 2, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (B : ℝ) (_hB : 1 ≤ B) :
    let L := bound 2 γ q B (Pair.whiteK q)
    L ≠ ∞ ∧ ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) ω ≤ L := by
  have hn := positive A hξ (by linarith) hg'.le
  have p := pred hm hx.paths.predictable hy.paths.predictable ξ γ
  obtain ⟨px,lx,ex⟩ := white_full hA hξ hn hx
  obtain ⟨py,ly,ey⟩ := white_full hA hξ hn hy
  have f := white_clock r 2 px lx py ly p
  obtain ⟨s,hs,⟨c⟩⟩ := Tail.basis_exists ℝ
  letI : Countable s := hs.to_subtype
  obtain ⟨J,hJ⟩ := Tail.walsh_exists c W p f
  obtain ⟨M,hM,em⟩ := white_restart hm hn hx r 2
  obtain ⟨N,hN,en⟩ := white_restart hm hn hy r 2
  have hK : Pair.whiteK q ≠ ∞ := ENNReal.ofReal_ne_top
  exact ⟨bound_ne (by norm_num) le_rfl hg hg' (zero_lt_one.trans hq) B hK,
    cut_transfer_on_window (by norm_num) le_rfl hg hg' hq hK hr hξ hx.paths hy.paths ho f
      (white_mass (hx.paths.gaussian rfl) (hy.paths.gaussian rfl) ex ey hJ) em en
      (Pair.white_maximal hq.le hJ (white_sub hn hM hN p f)) B⟩

#print axioms white_cut_moment_on_window
#print axioms jump_cut_moment_on_window
end DotBias6
