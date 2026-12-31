import Unified.Theory12.BandMart

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {H K B : ℝ≥0 → Ω → ℝ → ℝ} {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {a b : ℝ≥0} {X Y Z : ℝ≥0 → Ω → ℝ}

variable {D : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ} {A : Set ℝ}

variable [F.IsRightContinuous] [F.IsComplete P]

def CoupledSite (W : WhiteNoise P F) (D X Y : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F D ∧ (∀ ω, Continuous (fun t => D t ω)) ∧
  ∃ H K : ℝ≥0 → Ω → ℝ → ℝ, ∃ p : PredictableField F H, ∃ q : PredictableField F K,
    LocallySquareIntegrable P H ∧ LocallySquareIntegrable P K ∧
      IsLocalIntegral W p X ∧ IsLocalIntegral W q Y ∧ ∃ C A, SiteDiff D H K C A

def crosses (d : ℝ≥0 → ℝ) (T : ℝ≥0) (k i j : ℕ) : Prop :=
  denseSeq ℝ≥0 i ≤ denseSeq ℝ≥0 j ∧ denseSeq ℝ≥0 j ≤ T ∧
    ∀ r ∈ Ioc (denseSeq ℝ≥0 i) (denseSeq ℝ≥0 j), d r ∈ Icc 0 (width k)

theorem band_representation (rule : GridStopRule W) (h : CoupledSite W D X Y) (T : ℝ≥0) :
    ∃ Z : ℕ → ℝ≥0 → Ω → ℝ, (∀ k, Martingale (Z k) F P) ∧
      (∀ k t, MemLp (Z k t) 2 P) ∧
      Tendsto (fun k => ∫ ω, Z k T ω ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, ∀ k i j, crosses (fun t => D t ω) T k i j →
        let a := denseSeq ℝ≥0 i
        let b := denseSeq ℝ≥0 j
        Z k b ω - Z k a ω =
          (width k)⁻¹ * ((X b ω - X a ω) - (Y b ω - Y a ω)) := by
  obtain ⟨hd,hc,H,K,p,q,hf,kf,hx,hy,C,A,has⟩ := h
  have hp := strip_pred hd hc p q
  obtain ⟨Z,hm,hi,hz,he,hl⟩ := band_mart W has T hp
  refine ⟨Z,hm,hi,hl,ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_⟩
  by_cases hab : denseSeq ℝ≥0 i ≤ denseSeq ℝ≥0 j
  · by_cases ht : denseSeq ℝ≥0 j ≤ T
    · have ha := band_agree rule p q ((hp k).timeWindow 0 T) hf kf (strip_mem has T k (hp k))
        hx hy (he k) (hz k) hd hc hab (width k) (width k)⁻¹ (by
          intro s hs ω hw y
          have hb : s ∈ Ioc 0 T := ⟨bot_le.trans_lt hs.1,hs.2.trans ht⟩
          simp only [timeWindow,ite_eq_left hb,strip,ite_eq_left hw])
      exact ha.mono fun _ hw hh => hw hh.2.2
    exact ae_of_all _ fun _ h => False.elim (ht h.2.1)
  exact ae_of_all _ fun _ h => False.elim (hab h.1)

def quietBand (T : ℝ≥0) (d x y : ℝ≥0 → ℝ) (k : ℕ) : Prop :=
  ∀ i j, crosses d T k i j →
    let a := denseSeq ℝ≥0 i
    let b := denseSeq ℝ≥0 j
    (x b - x a) - (y b - y a) ≤ width k / 4

theorem quiet_scales (rule : GridStopRule W) (sq : SquareRule P F)
    {ι : Type*} [Fintype ι] {U V L : ι → ℝ≥0 → Ω → ℝ}
    (h : ∀ i, CoupledSite W (U i) (V i) (L i)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ᶠ k in atTop, ∀ i,
      quietBand T (fun t => U i t ω) (fun t => V i t ω) (fun t => L i t ω) k := by
  choose Z hm hi hl he using fun i => band_representation rule (h i) T
  have hs := small_samples (X := fun k i => Z i k) sq (fun k i => hm i k)
    (fun k i => hi i k) hl
  filter_upwards [hs,ae_all_iff.mpr he] with ω hw ha
  refine hw.mono fun k hk i r s hcross => ?_
  have h1 := (abs_lt.mp (hk i r)).1
  have h2 := (abs_lt.mp (hk i s)).2
  rw [sample,min_eq_left (hcross.1.trans hcross.2.1)] at h1
  rw [sample,min_eq_left hcross.2.1] at h2
  have hb := ha i k r s hcross
  dsimp only at hb ⊢
  have ht := (inv_mul_le_iff₀ (width_pos k)).mp
    (hb.ge.trans (show _ ≤ (1:ℝ)/4 by linarith))
  linarith

end Unified.Theory12
