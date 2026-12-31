import Unified.DotTakeover.NG.Floor
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

theorem Formula.congr {V D V' D' : FiniteMeasure ℝ → ℝ}
    {Q Q' : FiniteMeasure ℝ → ℝ → ℝ} {t : ℝ≥0}
    (h : Formula P μ X u γ σ t V D Q)
    (he : ∀ᵐ ω ∂P, V (X (endTime σ t ω) ω) - V μ = V' (X (endTime σ t ω) ω) - V' μ)
    (hd : ∀ᵐ p ∂stopped P σ, D (preState X p) = D' (preState X p))
    (hq : ∀ᵐ p ∂(stopped P σ).prod volume, Q (preState X p.1) p.2 = Q' (preState X p.1) p.2) :
    Formula P μ X u γ σ t V' D' Q' := by
  obtain ⟨hi,hj,hk,hv⟩ := h
  let Y := fun ω => V (X (endTime σ t ω) ω)
  let Y' := fun ω => V' (X (endTime σ t ω) ω)
  have he' : (fun ω => Y ω - V μ + V' μ) =ᵐ[P] Y' :=
    he.mono fun ω h => (eq_sub_iff_add_eq.mp h)
  have hq' := hq.mono fun p h => congrArg (fun z => z * rate u (2*γ) p) h
  have hy : Integrable Y' P :=
    ((hi.sub (integrable_const (V μ))).add (integrable_const (V' μ))).congr he'
  refine ⟨hy,hj.congr hd,hk.congr hq',?_⟩
  have hx : (∫ ω, Y ω - V μ ∂P) = ∫ ω, Y' ω - V' μ ∂P := integral_congr_ae he
  rw [integral_sub hi (integrable_const _),integral_sub hy (integrable_const _),
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at hx
  exact hx.symm.trans (hv.trans (congrArg₂ (· + ·) (integral_congr_ae hd) (integral_congr_ae hq')))

theorem shape_stopped_ito (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : a ≤ h) (k x : ℝ)
    {v : ℝ → ℝ} (hv : Test v) {K : ℝ → ℝ → ℝ} (hk : SmoothSum K)
    {φ : Vec 3 → ℝ} (hφ : ContDiffOn ℝ 2 φ positiveDomain) :
    let w := Theory09.weight h k x
    let V := fun ρ => φ (readThree w v K ρ)
    let D := fun ρ => directional φ (readThree w v K ρ) (heatThree w v K ρ)
    Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V D (rightSecond V) := by
  intro w V D
  have hw : Test w := Test.heat (ha.trans_le hh) _ _
  obtain ⟨d,hd,hl⟩ := weight_floor ha hh x k hn
  obtain ⟨ψ,hψ,he⟩ := extend_positive hφ hd
  have hc (ρ : FiniteMeasure ℝ) (h : 1/(n:ℝ) ≤ anchor a ρ) :
      ψ =ᶠ[𝓝 (readThree w v K ρ)] φ := he _ (hl ρ h)
  apply (tensor_stopped_ito S ha n T t hw hv hk hψ).congr
  · filter_upwards [terminal_floor S.paths ha (2*γ) n T t] with ω ht
    rcases ht with ht | ⟨hs,h₀⟩
    · rw [ht,sub_self,sub_self]
    · exact congrArg₂ (· - ·) (hc _ hs).eq_of_nhds (hc _ h₀).eq_of_nhds
  · filter_upwards [stopped_state S.paths ha (2*γ) n T t] with p hp
    exact directional_congr (hc _ hp.2) _
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (stopped_state S.paths ha (2*γ) n T t)] with p hp
    apply rightSecond_congr
    intro b hb
    apply Filter.EventuallyEq.eq_of_nhds
    apply he
    let ρ := preState X p.1
    change d ≤ Gaussian.pair (move ρ p.2 b) w
    have hm : Gaussian.pair (move ρ p.2 b) w = Gaussian.pair ρ w + b*w p.2 :=
      congrFun (origin_move (f := fun _ : Fin 1 => w) (fun _ => hw) ρ p.2 hb) 0
    rw [hm]
    exact (hl _ hp.2).trans
      (le_add_of_nonneg_right (mul_nonneg hb (weight_nonneg (ha.trans_le hh) _ _ _)))

#print axioms shape_stopped_ito
end Unified.NG
