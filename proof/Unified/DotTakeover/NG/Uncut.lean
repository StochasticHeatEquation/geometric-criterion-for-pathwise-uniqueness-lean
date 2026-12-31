import Unified.DotTakeover.NG.Dom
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

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem terminal_mass (H : Paths.PathData P F 2 μ X u) (a j : ℝ) (n : ℕ) (T t : ℝ≥0) :
    let σ := shapeStop X u a j n T t
    ∀ᵐ ω ∂P, ((X (endTime σ t ω) ω).mass:ℝ) ≤ μ.mass + n := by
  intro σ
  filter_upwards [H.gaussian rfl,H.cadlag,H.initial] with ω hc hd hi
  let s := endTime σ t ω
  change ((X s ω).mass:ℝ) ≤ _
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs|hs
  · rw [← hs,hi]
    exact le_add_of_nonneg_right (by positivity)
  have hle : (s : WithTop ℝ≥0) ≤ σ ω :=
    (endTime_eq (σ := σ) (t := t) (fun _ => min_le_left ..) ω).le
  simp only [σ,shapeStop,le_min_iff,WithTop.coe_le_coe] at hle
  have he := Clock.left_mass_le hd hs hle.2.1
  rw [(hc.continuousAt.continuousWithinAt (s := Iic s)).leftLim_eq] at he
  exact he.trans (le_add_of_nonneg_left (by positivity))

def Formula (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (γ : ℝ) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (V D : FiniteMeasure ℝ → ℝ) (Q : FiniteMeasure ℝ → ℝ → ℝ) :=
  let ν := stopped P σ
  let Y := fun ω => V (X (endTime σ t ω) ω)
  let H := fun p => D (preState X p)
  let R := fun p : (Ω × ℝ) × ℝ => Q (preState X p.1) p.2 * rate u (2*γ) p
  Integrable Y P ∧ Integrable H ν ∧ Integrable R (ν.prod volume) ∧
    (∫ ω, Y ω ∂P) - V μ = (∫ p, H p ∂ν) + ∫ p, R p ∂ν.prod volume

set_option maxHeartbeats 1400000 in
theorem uncut_stopped_ito {d : ℕ} (S : Gaussian.Solution W γ μ X u)
    (ha : 0 < a) (n : ℕ) (T t : ℝ≥0) (f : Fin d → ℝ → ℝ)
    (hf : ∀ i, Test (f i)) (φ : Vec d → ℝ) (hφ : ContDiff ℝ 2 φ) :
    Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t
      (fun ρ => φ (origin ρ f))
      (fun ρ => fderiv ℝ φ (origin ρ f) (heatVector f ρ))
      (fun ρ y => fderiv ℝ (fderiv ℝ φ) (origin ρ f) (atomVector f y) (atomVector f y)) := by
  let σ := shapeStop X u a (2*γ) n T t
  let ν := stopped P σ
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have : IsFiniteMeasure ν := stopped_finite hσ (t := t) (fun _ => min_le_left ..)
  let E := fun ω => X (endTime σ t ω) ω
  let L := fun p => preState X p
  let G := fun p : Vec d × Vec d => fderiv ℝ φ p.1 p.2
  let J := fun p : Vec d × Vec d => fderiv ℝ (fderiv ℝ φ) p.1 p.2 p.2
  have hg : Continuous G := ((first_cont hφ).continuous.comp continuous_fst).clm_apply continuous_snd
  have hj : Continuous J := (((second_cont hφ).comp continuous_fst).clm_apply
    continuous_snd).clm_apply continuous_snd
  have hc (k) := gaussian_stopped_ito S ha n T t (truncs f k) (fun i => (hf i).cut k) φ hφ
  obtain ⟨C,hC,hb⟩ := trunc_bounds hf
  have hy := bounded_limit (P := P) (U := fun k ω => origin (E ω) (truncs f k))
    (V := fun k ω => origin (E ω) (truncs f k))
    (G := fun p => φ p.1) (A := C*(μ.mass+n:ℝ)) (B := C*(μ.mass+n:ℝ))
    (hφ.continuous.comp continuous_fst) (fun k => (hc k).1)
    ((terminal_mass S.paths a (2*γ) n T t).mono fun ω hw k =>
      let he := ((hb k).1 (E ω)).1.trans (mul_le_mul_of_nonneg_left hw hC)
      ⟨he,he⟩) (fun ω => trunc_origin hf (E ω)) (fun ω => trunc_origin hf (E ω))
  have hpre : ∀ᵐ p ∂ν, ∀ k, ‖origin (L p) (truncs f k)‖ ≤ C*n ∧
      ‖heatVector (truncs f k) (L p)‖ ≤ C*n := by
    filter_upwards [stopped_state S.paths ha (2*γ) n T t] with p hp k
    have he := mul_le_mul_of_nonneg_left hp.1 hC
    exact ⟨((hb k).1 (L p)).1.trans he,((hb k).1 (L p)).2.trans he⟩
  have hd := bounded_limit (P := ν) (U := fun k p => origin (L p) (truncs f k))
    (V := fun k p => heatVector (truncs f k) (L p))
    hg (fun k => (hc k).2.1) hpre (fun p => trunc_origin hf (L p)) (fun p => trunc_heat hf (L p))
  have hq := paired_limit (P := ν.prod volume) (U := fun k p => origin (L p.1) (truncs f k))
    (V := fun k p => atomVector (truncs f k) p.2) (Z := rate u (2*γ))
    hj (fun k => (hc k).2.2.1) (shape_clock S.paths ha (2*γ) n T t)
    ((Measure.quasiMeasurePreserving_fst.ae hpre).mono fun p hp k => ⟨(hp k).1,(hb k).2 p.2⟩)
    (fun p => trunc_origin hf (L p.1)) (fun p => trunc_atom f p.2)
  refine ⟨hy.1,hd.1,hq.1,?_⟩
  have h₀ := (hφ.continuous.tendsto _).comp (trunc_origin hf μ)
  exact tendsto_nhds_unique (hy.2.sub h₀)
    ((hd.2.add hq.2).congr fun k => (hc k).2.2.2.symm)

#print axioms uncut_stopped_ito
end Unified.NG
