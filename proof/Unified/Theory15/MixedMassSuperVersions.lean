import Unified.Theory15.MixedMassSuperFatou

/- Preserve both the original noise and the precise stopped process.
   Jump localization uses the closed amplitude clock on increasing horizons. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SheTheorem
open scoped NNReal ENNReal
open RegularizedBounds (mass mass_adapted)
namespace Unified.Theory15
open Local16.ClockRoot
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
    {u b : Paths.Field Ω} {a : ℝ} {I : ℝ≥0 → Ω → ℝ}

structure LocalVersion (F : Filtration ℝ≥0 m) (P : Measure Ω)
    (I : ℝ≥0 → Ω → ℝ) : Prop where
  zero : I 0 =ᵐ[P] 0
  adapted : StronglyAdapted F I
  cadlag : ∀ ω, IsCadlag (fun t => I t ω)
  localMartingale : Locally (fun Z => Martingale Z F P) F I P
  stops : ∃ τ, IsLocalizingSequence F τ P ∧ ∀ n, Martingale (stoppedProcess I (τ n)) F P

namespace MassRead
def cut (a : ℝ) (b : Paths.Field Ω) (n : ℕ) := hit n a b (n+1)

omit m in
theorem cut_mono (a : ℝ) (b : Paths.Field Ω) (ω : Ω) :
    Monotone (fun n => cut a b n ω) := by
  intro i j hij
  have hji : (i:ℝ≥0) ≤ j := Nat.cast_le.mpr hij
  refine le_csInf (show (Local16.RootAux.hitSet j (accrued a b ω) (j+1)).Nonempty from
    ⟨j,Or.inl rfl⟩) ?_
  intro r hr
  have hle : cut a b i ω ≤ i := hit_le ω
  rcases hr with hr|hr
  · exact hle.trans (hji.trans hr.ge)
  rcases le_total (i:ℝ≥0) r with he|he
  · exact hle.trans he
  exact csInf_le (OrderBot.bddBelow _)
    (show r ∈ Local16.RootAux.hitSet i (accrued a b ω) (i+1) from
      Or.inr ⟨he,(add_le_add (Nat.cast_le.mpr hij) le_rfl).trans hr.2⟩)

omit [IsProbabilityMeasure P] in
theorem cut_sequence [F.IsRightContinuous] (hp : Paths.PredictableField F.predictable b)
    (hf : ∀ᵐ ω ∂P, ∀ t, accrued a b ω t ≠ ∞) :
    IsLocalizingSequence F (fun n ω => (cut a b n ω : WithTop ℝ≥0)) P := by
  refine ⟨⟨fun _ => hit_stop hp,?_⟩,ae_of_all _ fun ω _ _ h =>
    WithTop.coe_le_coe.mpr (cut_mono a b ω h)⟩
  filter_upwards [hf] with ω hw
  apply tendsto_order.mpr
  refine ⟨?_,fun r hr => (not_top_lt hr).elim⟩
  intro r hr
  cases r using WithTop.recTopCoe with
  | top => exact (lt_irrefl _ hr).elim
  | coe t =>
    obtain ⟨k,hk⟩ := exists_nat_gt t
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (hw t)
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hn'
    have ht := hk.trans_le (Nat.cast_le.mpr hn)
    have hc : accrued a b ω t < (n:ℝ≥0∞)+1 :=
      hj.trans_le ((Nat.cast_le.mpr hn').trans le_self_add)
    exact WithTop.coe_lt_coe.mpr (lt_of_not_ge fun h =>
      hc.not_ge ((closed_hit (hw n) ht).mp h))

end MassRead

variable [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- The normalization of the white stochastic term is retained inside the
    local martingale, both before and after stopping. -/
theorem white_constant_version (data : Paths.WeakData P F 2 μ X u)
    (g : Gaussian.RootInput W 1 μ X b) :
    ∃ (p : PredictableField F (Gaussian.integrand 1 b 1))
      (l : LocallySquareIntegrable P (Gaussian.integrand 1 b 1)),
      (∀ ω, Continuous (fun t => Real.sqrt 2 * localIntegral W p l t ω)) ∧
      LocalVersion F P (fun t ω => Real.sqrt 2 * localIntegral W p l t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass:ℝ) + Real.sqrt 2 * localIntegral W p l t ω := by
  obtain ⟨p,l,hc,he⟩ := RegularizedBounds.white_identity data g
  obtain ⟨_,hz,had,_,hm⟩ := localIntegral_spec W p l
  let I := fun t ω => Real.sqrt 2 * localIntegral W p l t ω
  have h0 : I 0 =ᵐ[P] 0 := ae_of_all _ fun ω => by simp [I,hz]
  have ha : StronglyAdapted F I := fun t => stronglyMeasurable_const.mul (had t)
  have hτ := l.isLocalizingSequence p
  have hs (n) : Martingale (stoppedProcess I (energyStop (Gaussian.integrand 1 b 1) n)) F P :=
    (hm n).smul (Real.sqrt 2)
  exact ⟨p,l,hc,⟨h0,ha,fun ω => (hc ω).isCadlag, MassRead.to_locally h0 hτ hs,
    _,hτ,hs⟩,he⟩

/-- The compensated integral is localized by the original clock. A stopped
    root moment is proved here from the cap alone, for every finite horizon. -/
theorem jump_constant_version (data : Paths.WeakData P F α.val μ X u)
    (g : Stable.RootInput D 1 μ X b) :
    ∃ I, Stable.Compensated D (Stable.timeMarkField 1 b 1) I ∧ LocalVersion F P I ∧
      ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass:ℝ) + I t ω := by
  obtain ⟨I,hi,ha,hc,he⟩ := RegularizedBounds.jump_identity data g
  have hz := RegularizedBounds.jump_zero hi
  let σ := MassRead.cut α.val b
  have hτ := MassRead.cut_sequence g.predictable (RegularizedBounds.jump_fin g)
  have hs (n : ℕ) : Martingale (stoppedProcess I (fun ω => (σ n ω : WithTop ℝ≥0))) F P := by
    have hstop : IsStoppingTime F (fun ω => (σ n ω : WithTop ℝ≥0)) := hτ.isStoppingTime n
    have hp := zero_lt_one.trans α.property.1
    have hb (ω : Ω) (t : ℝ≥0) :
        RegularizedBounds.clock α.val (RegularizedBounds.clip (σ n) b) ω t ≤ (n:ℝ≥0∞)+1 := by
      rw [RegularizedBounds.clip_clock _ _ hp]
      exact (accrued_mono α.val b ω (min_le_right ..)).trans
        (cap_B (m:=(n:ℝ≥0∞)+1) (T:=n) (a:=α.val) (v:=b) ω)
    have hr : RegularizedBounds.RootMoment P α.val (RegularizedBounds.clip (σ n) b) := by
      intro t
      refine (lintegral_mono (fun ω => ENNReal.rpow_le_rpow (hb ω t)
        (one_div_nonneg.mpr hp.le))).trans_lt ?_
      rw [lintegral_const,measure_univ,mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) (by simp)
    have hclip := RegularizedBounds.jump_clip g.predictable hstop
      (ae_of_all _ fun ω t => (hb ω t).trans_lt (by simp)) hi
    have hm := RegularizedBounds.jump_true (RegularizedBounds.clip_pred hstop g.predictable)
      (B:=1) (fun _ => by simp) hr hclip
    have hfun : stoppedProcess I (fun ω => (σ n ω : WithTop ℝ≥0)) =
        (fun s ω => I (min s (σ n ω)) ω) := by
      funext s ω
      unfold stoppedProcess
      rw [← WithTop.coe_min]
      rfl
    rw [hfun]
    exact hm
  exact ⟨I,hi,⟨hz,fun t => (ha t).stronglyMeasurable,hc,MassRead.to_locally hz hτ hs,
    _,hτ,hs⟩,he⟩

end Unified.Theory15
