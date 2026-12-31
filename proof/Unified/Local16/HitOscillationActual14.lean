import Unified.Local16.BiasedHitLowMassActual14
import Unified.Local16.HitSamplingActual14
import Unified.Local16.HitOscillationMain14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {γ α : ℝ}
    {L : ClockRoot.Driver P F α} {c : SHEClosed.Conditional.Scheme α} {d : ℝ}

theorem sampling_bias_data (hX : SchemePath L c γ μ X u) (hY : SchemePath L c γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hdeq : (μ.mass:ℝ)-(ν.mass:ℝ)=d) :
    let Q := Bias.law P (ratio X Y d) 2
    IsProbabilityMeasure Q ∧ ∀ᵐ ω ∂Q, ∀ t ≤ 2, 0 < ratio X Y d t ω := by
  obtain ⟨_,_,hx⟩ := original_inputs hX
  obtain ⟨_,_,hy⟩ := original_inputs hY
  have hm := sampling_ratio_martingale hX hY d
  have hn := ratio_nonneg ho hd
  have h0 : ∀ᵐ ω ∂P, ratio X Y d 0 ω = 1 := by
    filter_upwards [hx.initial,hy.initial] with ω hw hv
    rw [ratio,massDifference,hw,hv,hdeq,div_self hd.ne']
  have hc : ∀ᵐ ω ∂P, IsCadlag (fun t => ratio X Y d t ω) := by
    have h := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
    filter_upwards [hx.cadlag,hy.cadlag] with ω hw hv
    exact ((hw.continuous_comp h).sub (hv.continuous_comp h)).continuous_comp
      (continuous_id.div_const d)
  refine ⟨Bias.probability hm hn h0 2,?_⟩
  filter_upwards [Bias.positive hm hn hc h0 2] with ω hω t ht
  obtain ⟨b,hb,hb'⟩ := hω
  exact hb.trans_le (hb' t ht).1

/-- Exact original sampling-grid component. The three named upstream
estimates are explicit: low-mass (uses short-Laplace), hit-exceedance-tail,
and the low-entropy maximal mass bound. All other steps, including actual
mass-change heat mean, all-time positivity, likelihood ratio, first-hit
partition and absorption are derived here from the original paths. -/
theorem hit_oscillation_sampling_conditional (hX : SchemePath L c γ μ X u)
    (hY : SchemePath L c γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hdeq : (μ.mass:ℝ)-(ν.mass:ℝ)=d)
    (s1 q τ Δ : ℝ≥0) (n : ℕ) (hn : (n:ℝ≥0)*Δ ≤ τ)
    (hq : 0 < q) (hτ : 0 < τ) (hτq : τ ≤ q) (hT : sampleTerminal s1 q τ ≤ 2)
    (x R η H0 c0 C0 C1 A Clo Ctail : ℝ)
    (hR : 8 ≤ R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hClo : 0 ≤ Clo) (hCtail : 0 ≤ Ctail) (hA : 4*(Clo+2*Ctail) ≤ A)
    (CM M tailErr lowErr badErr : ℝ) (hCM : 0 ≤ CM) (_hM : 0 < M)
    (htErr : 0 ≤ tailErr) (hlErr : 0 ≤ lowErr) (hbErr : 0 ≤ badErr)
    (hLow : let Q := Bias.law P (ratio X Y d) 2
      let v := sampleGrid s1 q Δ n
      let T := sampleTerminal s1 q τ
      let B := outerBall x R (q:ℝ)
      let H := sampleH X Y s1 v x q R η τ (k α γ) (massPower α γ) H0 c0 C0 C1 A
      (∫⁻ ω in hit H ∩ low X T B (η^2), normalized X Y T (testOne B) ω ∂Q) ≤
        ENNReal.ofReal (Clo*η^2*(τ:ℝ)^(-massPower α γ))*Q (hit H)+ENNReal.ofReal lowErr)
    (hBad : Bias.law P (ratio X Y d) 2 {ω | ∃ t ≤ 2, η < massDifference X Y ω t} ≤ ENNReal.ofReal badErr)
    (hTail : let v := sampleGrid s1 q Δ n
      let T := sampleTerminal s1 q τ
      let H := sampleH X Y s1 v x q R η τ (k α γ) (massPower α γ) H0 c0 C0 C1 A
      ∀ i S, MeasurableSet[F (v i)] S → S ⊆ first H i ∩ goodMass X Y (v i) η →
        P (S ∩ (low X T (outerBall x R q) (η^2))ᶜ) ≤
          ENNReal.ofReal (Ctail*η*(τ:ℝ)^(-massPower α γ) + CM*(q:ℝ)^M + tailErr) * P S) :
    let Q := Bias.law P (ratio X Y d) 2
    let v := sampleGrid s1 q Δ n
    let T := sampleTerminal s1 q τ
    let H := sampleH X Y s1 v x q R η τ (k α γ) (massPower α γ) H0 c0 C0 C1 A
    (∫⁻ ω, hitWeight H (sampleW X Y v x R q) ω ∂Q) ≤
      4*(∫⁻ ω in oscLog (ratio X Y d) (s1+q) T, normalized X Y T (testOne (outerBall x R q)) ω ∂Q) +
        ENNReal.ofReal (8*CM*(q:ℝ)^M + 8*tailErr + 4*lowErr + 4*badErr) := by
  let Q := Bias.law P (ratio X Y d) 2
  let v := sampleGrid s1 q Δ n
  let T := sampleTerminal s1 q τ
  let H := sampleH X Y s1 v x q R η τ (k α γ) (massPower α γ) H0 c0 C0 C1 A
  obtain ⟨_,_,hx⟩ := original_inputs hX
  obtain ⟨_,_,hy⟩ := original_inputs hY
  have hm := sampling_ratio_martingale hX hY d
  obtain ⟨hQ,hPos⟩ := sampling_bias_data hX hY ho hd hdeq
  have hrange := fun i : Fin n => sampleGrid_range s1 q Δ τ hn i
  have hvs (i : Fin n) : s1+q ≤ v i := (hrange i).1
  have hvt (i : Fin n) : v i < T := by
    have hle := (hrange i).2.1
    rcases hle.eq_or_lt with he | hlt
    · have hh := (hrange i).2.2.1
      rw [he,tsub_self,NNReal.coe_zero] at hh
      exact False.elim ((not_le.mpr (show (0:ℝ)<τ from hτ)) hh)
    · exact hlt
  have hshort (i : Fin n) : (T:ℝ)-v i ≤ 2*(q:ℝ) := by
    have hh := (hrange i).2.2.2
    rw [NNReal.coe_sub (hvt i).le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (show (τ:ℝ) ≤ q from hτq) (by norm_num))
  have hH := sampleH_meas (s1:=s1) (v:=v) (x:=x) (q:=q) (R:=R) (η:=η) (τ:=τ)
    (k:=k α γ) (a:=massPower α γ) (H0:=H0) (c0:=c0) (C0:=C0) (C1:=C1) (A0:=A)
    hx.adapted hy.adapted ho (fun i => le_self_add.trans (hvs i))
  have hpos' : ∀ᵐ ω ∂Q, ∀ t ∈ Icc (s1+q) T, 0 < ratio X Y d t ω := by
    filter_upwards [hPos] with ω hw t ht
    exact hw t (ht.2.trans hT)
  have hHeatX := (regularized_bounds hX (B:=μ.mass) le_rfl).1.heat
  have hHeatY := (regularized_bounds hY (B:=ν.mass) le_rfl).1.heat
  let e := ENNReal.ofReal (CM*(q:ℝ)^M + tailErr)
  have he : 0 ≤ CM*(q:ℝ)^M+tailErr :=
    add_nonneg (mul_nonneg hCM (Real.rpow_nonneg q.coe_nonneg _)) htErr
  have hLead : 0 ≤ Ctail*η*(τ:ℝ)^(-massPower α γ) := by positivity
  have hTail' : ∀ i S, MeasurableSet[F (v i)] S → S ⊆ first H i ∩ goodMass X Y (v i) η →
    P (S ∩ (low X T (outerBall x R q) (η^2))ᶜ) ≤
      (ENNReal.ofReal (Ctail*η*(τ:ℝ)^(-massPower α γ))+e)*P S := by
    intro i S hS hsub
    have hh := hTail i S hS hsub
    have hh' : ENNReal.ofReal (Ctail*η*(τ:ℝ)^(-massPower α γ) + CM*(q:ℝ)^M + tailErr) =
        ENNReal.ofReal (Ctail*η*(τ:ℝ)^(-massPower α γ)) + e := by
      rw [add_assoc,ENNReal.ofReal_add hLead he]
    rwa [hh'] at hh
  have hf := hit_oscillation_bound (x:=x) (massExp:=massPower α γ) (C0:=Clo) (C1:=Ctail) hx.adapted hy.adapted hHeatX hHeatY ho hd hm hQ hpos'
    (sampleGrid_mono s1 q Δ n) hH hvs hvt hT (show 0 < (q:ℝ) from hq) hR hshort
    (show 0 < (τ:ℝ) from hτ) hη0 hη1 hClo hCtail hA
    (fun i ω hω => sample_first_threshold hω) (ENNReal.ofReal_ne_top (r:=CM*(q:ℝ)^M+tailErr))
    hLow hBad hTail'
  change _ ≤ _
  refine hf.trans_eq ?_
  have heq : 8*e+4*ENNReal.ofReal lowErr+4*ENNReal.ofReal badErr =
      ENNReal.ofReal (8*CM*(q:ℝ)^M+8*tailErr+4*lowErr+4*badErr) := by
    dsimp only [e]
    rw [show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,
      show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) he) (mul_nonneg (by norm_num) hlErr),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) he) (mul_nonneg (by norm_num) hlErr))
        (mul_nonneg (by norm_num) hbErr)]
    congr 1
    ring
  rw [← heq]
  simp only [add_assoc,T,outerBall,e]

theorem hit_oscillation_error_vanish {tailErr lowErr badErr : ℕ → ℝ}
    (ht : Tendsto tailErr atTop (𝓝 0)) (hl : Tendsto lowErr atTop (𝓝 0))
    (hb : Tendsto badErr atTop (𝓝 0)) :
    Tendsto (fun n => 8*tailErr n+4*lowErr n+4*badErr n) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using ((ht.const_mul 8).add (hl.const_mul 4)).add (hb.const_mul 4)

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.sampling_bias_data
#print axioms SHEG14.FirstHit.hit_oscillation_sampling_conditional
#print axioms SHEG14.FirstHit.hit_oscillation_error_vanish
