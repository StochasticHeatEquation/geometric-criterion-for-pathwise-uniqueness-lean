import Unified.Theory09.ScaledSlots

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

def finalPair (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (K : ℝ → ℝ → ℝ) (ω : Ω) := squarePair K (X (endTime σ t ω) ω)

def preHeat (X : Paths.Process Ω) (K : ℝ → ℝ → ℝ) (p : Ω × ℝ) :=
  heatSlot K (preState X p)

def transposeK (K : ℝ → ℝ → ℝ) (y z : ℝ) := K z y

def heatMean (P : Measure Ω) (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0)
    (K : ℝ → ℝ → ℝ) :=
  (∫ p, preHeat X K p ∂stopped P σ) + ∫ p, preHeat X (transposeK K) p ∂stopped P σ

def kernelFormula (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (K : ℝ → ℝ → ℝ) (q : ℝ) : Prop :=
  Integrable (finalPair X σ t K) P ∧ Integrable (preHeat X K) (stopped P σ) ∧
    Integrable (preHeat X (transposeK K)) (stopped P σ) ∧
    (∫ ω, finalPair X σ t K ω ∂P) - squarePair K μ = heatMean P X σ K + q

def kernelLimits (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (K : ℕ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (fun i => squarePair (K i) μ) atTop (𝓝 (squarePair G μ)) ∧
  Tendsto (fun i => ∫ ω, finalPair X σ t (K i) ω ∂P) atTop
    (𝓝 (∫ ω, finalPair X σ t G ω ∂P)) ∧
  Tendsto (fun i => ∫ p, preHeat X (K i) p ∂stopped P σ) atTop
    (𝓝 (∫ p, preHeat X G p ∂stopped P σ)) ∧
  Tendsto (fun i => ∫ p, preHeat X (transposeK (K i)) p ∂stopped P σ) atTop
    (𝓝 (∫ p, preHeat X (transposeK G) p ∂stopped P σ))

variable [F.IsRightContinuous] [F.IsComplete P]

theorem kernel_passage (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (K : ℕ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (Z : ℕ → Ω → ℝ) (q : ℝ) {B : ℝ}
    (hb : ∀ᶠ i in atTop, ∀ x y, |K i x y| ≤ B)
    (ht : ∀ x y, Tendsto (fun i => K i x y) atTop (𝓝 (G x y)))
    (hd : TendstoUniformly (fun i (p : ℝ × ℝ) => slot (K i) p.1 p.2)
      (fun p => slot G p.1 p.2) atTop)
    (he : TendstoUniformly (fun i (p : ℝ × ℝ) => slot (transposeK (K i)) p.1 p.2)
      (fun p => slot (transposeK G) p.1 p.2) atTop) :
    let σ := shapeStop X u a (2*γ) n T t
    (∀ i, Contraction μ X σ t (K i) (Z i)) →
    Tendsto (fun i => ∫ ω, Z i ω ∂P) atTop (𝓝 q) →
    kernelLimits P μ X σ t K G ∧ kernelFormula P μ X σ t G q := by
  intro σ hZ hq
  let ν := stopped P σ
  have : IsFiniteMeasure ν := stopped_finite (shapeStop_time S.paths ha (2*γ) n T t)
    (t := t) (fun _ => min_le_left ..)
  have hs := fun i => (hZ i).smooth
  have hr (i) := gaussian_tensor S ha n T t (hZ i)
  have h₀ := square_limit hs hb ht μ
  obtain ⟨hY,h₁⟩ := square_mean_limit (fun ω => X (endTime σ t ω) ω)
    (stopped_terminal_mass S.paths a (2*γ) n T t) hs hb ht (fun i => (hr i).1)
  have hm : ∀ᵐ p ∂ν, ((preState X p).mass:ℝ) ≤ n :=
    (stopped_state S.paths ha (2*γ) n T t).mono fun _ hp => hp.1
  obtain ⟨hD,h₂⟩ := heatSlot_mean (preState X) hm hs hd (fun i => (hr i).2.1)
  obtain ⟨hE,h₃⟩ := heatSlot_mean (preState X) hm (fun i => (hs i).swap) he
    (fun i => (hr i).2.2.1)
  refine ⟨⟨h₀,h₁,h₂,h₃⟩,hY,hD,hE,?_⟩
  refine tendsto_nhds_unique (h₁.sub h₀) (((h₂.add h₃).add hq).congr' ?_)
  filter_upwards with i
  have hx := (contraction_mean S ha n T t (hZ i)).2.2
  rw [hx]
  exact (hr i).2.2.2.2.symm

end Unified.Theory09
