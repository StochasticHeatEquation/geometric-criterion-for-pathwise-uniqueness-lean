import Actual.TerminalPower
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
open PathSpace Tight Regularity
attribute [local instance] measure_borel measure_countable

abbrev Marginal := ProbabilityMeasure (FiniteMeasure ℝ)

/-- Full power solution laws, including zero starts. Foundation's
nonzero-start solution is available verbatim on the nonzero branch. -/
def StableAt (δ : Index) (γ : ℝ) (μ : FiniteMeasure ℝ) (t : ℝ≥0) (p : Marginal) :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
    (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R)
    (_ : H.IsRightContinuous) (D : MarkedPRM δ R H) (X : Paths.Process Λ) (u : Paths.Field Λ),
    LocalWeakSolution D γ μ X u ∧ Paths.PathData R H δ.val μ X u ∧
    (μ ≠ 0 → LocalSolution D γ μ X u) ∧ R.map (X t) = p.toMeasure

def GaussianAt (γ : ℝ) (μ : FiniteMeasure ℝ) (t : ℝ≥0) (p : Marginal) :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
    (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R)
    (_ : H.IsRightContinuous) (W : WhiteNoise R H) (X : Paths.Process Λ) (u : Paths.Field Λ),
    Gaussian.WeakSolution W γ μ X u ∧ Paths.PathData R H 2 μ X u ∧
    (μ ≠ 0 → Gaussian.Solution W γ μ X u) ∧ R.map (X t) = p.toMeasure

def distribution {U : Type*} [MeasurableSpace U] (R : Measure U) [IsProbabilityMeasure R]
    (Y : U → FiniteMeasure ℝ) (h : Measurable Y) : Marginal :=
  ⟨R.map Y,⟨by rw [Measure.map_apply h MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

variable [IsProbabilityMeasure P] [F.IsComplete P]

def stableLaw (D : MarkedPRM δ P F) (μ : FiniteMeasure ℝ)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (ht : 0 < t) {k : ℕ} (hk : 0 < k) : Marginal :=
  distribution P (fun ω => (stablePacket D μ hk hg hg' t ω).2)
    (observation_meas D (truncated δ hk) μ (.power (α:=δ.val)) hk (stable_range δ hg hg')
      ⟨δ.property.1,δ.property.2.le,hg,hg'⟩ ht)

def gaussianLaw {U : Type*} [l : MeasurableSpace U] {R : Measure U} {G : Filtration ℝ≥0 l}
    [IsProbabilityMeasure R] [G.IsComplete R] (D : MarkedPRM δ R G) (μ : FiniteMeasure ℝ)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t) {k : ℕ} (hk : 0 < k) : Marginal :=
  distribution R (fun ω => (gaussianPacket D μ hk hg hg' t ω).2)
    (observation_meas D (atomic δ hk) μ (.power (α:=2)) hk (white_range hg hg')
      ⟨by norm_num,le_rfl,hg,hg'⟩ ht)

variable [F.IsRightContinuous] (μ : FiniteMeasure ℝ) {j : ℕ → ℕ}
  (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

include hj in
theorem stable_marginal (D : MarkedPRM δ P F) (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (ht : 0 < t) :
    ∃ (φ : ℕ → ℕ) (p : Marginal), StrictMono φ ∧ StableAt δ γ μ t p ∧
      Tendsto (fun n => stableLaw D μ hg hg' ht (hp (φ n))) atTop (𝓝 p) := by
  obtain ⟨φ,Q,hQ,B,Y,u,hφ,_,_,_,_,hy,hpath,hs,h⟩ := stable_terminal μ hp hj D hg hg'
  let p := distribution (extended Q) (Y t) ((hy.paths.adapted t).mono ((joined Q F).le _) le_rfl)
  refine ⟨φ,p,hφ,⟨Extension Q,inferInstance,extended Q,inferInstance,joined Q F,
    inferInstance,inferInstance,B,Y,u,hy,hpath,hs,rfl⟩,?_⟩
  exact ((h t ht).continuous_comp continuous_snd).tendsto

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

include hj in
theorem gaussian_marginal (D : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t) :
    ∃ (φ : ℕ → ℕ) (p : Marginal), StrictMono φ ∧ GaussianAt γ μ t p ∧
      Tendsto (fun n => gaussianLaw (D (φ n)) μ hg hg' ht (hp (φ n))) atTop (𝓝 p) := by
  obtain ⟨φ,ν,G,W,hφ,h,law⟩ := gaussian_joint D μ hp hj .power hg hg'
  let _ : G.IsComplete (sampleLaw ν) := h.complete
  let _ : G.IsRightContinuous := h.right
  have hj' := hj.comp hφ.tendsto_atTop
  obtain ⟨hv,hl,he⟩ := display_input h.visible law
  obtain ⟨Y,hy⟩ := gaussian_solution W (fun n => D (φ n)) μ (k:=j ∘ φ)
    (fun n => hp (φ n)) hj' hg hg' hv hl (by rw [he]; exact law)
  let p := distribution (sampleLaw ν) (Y t) ((hy.paths.adapted t).mono (G.le _) le_rfl)
  refine ⟨φ,p,hφ,⟨Samples ν,inferInstance,sampleLaw ν,inferInstance,G,h.complete,
    h.right,W,Y,_,hy,gaussian_paths hy,fun hm => (gaussian_iff hm).mpr hy,rfl⟩,?_⟩
  have hh := gaussian_transfer (fun n => D (φ n)) μ (j:=j ∘ φ) (fun n => hp (φ n)) hj'
    W .power hg hg' hy.paths hl (by rw [he]; exact law) ht
  exact (hh.continuous_comp continuous_snd).tendsto

end SHEClosed.Actual.Slice
