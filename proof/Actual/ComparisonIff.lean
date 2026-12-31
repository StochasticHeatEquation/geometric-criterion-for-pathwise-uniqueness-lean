import Actual.Alternative
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
open Tight.Series TopologicalSpace
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {Y : Paths.Process Ω} {v : Paths.Field Ω} {ν : FiniteMeasure ℝ}
universe w

def StableUnique (δ : Index) (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : MarkedPRM δ Q G)
    {X Y : Paths.Process S} {u v : Paths.Field S},
    LocalSolution D γ μ X u → LocalSolution D γ μ Y v → ∀ᵐ ω ∂Q, ∀ t, X t ω = Y t ω

def StableComparison (δ : Index) (γ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : MarkedPRM δ Q G)
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
    μ.toMeasure ≤ ν.toMeasure → LocalSolution D γ μ X u → LocalSolution D γ ν Y v → ∀ᵐ ω ∂Q, Ordered X Y ω

theorem stable_comparison_iff :
    StableComparison.{w} δ γ ↔ ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → StableUnique.{w} δ γ μ := by
  constructor
  · intro hc μ _ S mS Q hQ G hG hC D X Y u v hx hy
    exact antisymm_order (hc D le_rfl hx hy) (hc D le_rfl hy hx)
  intro hu S mS P hP F hr hC D μ ν X Y u v hle hx hy
  let M := fun i : Bool => cond i ν μ
  let A := fun i : Bool => cond i Y X
  let f := fun i : Bool => cond i v u
  have ha : ∀ i, LocalSolution D γ (M i) (A i) (f i) := by
    intro i
    cases i
    · exact hx
    exact hy
  obtain ⟨Q,hQ,B,C,b',h,_,_,ha',hc,ho⟩ := stable_coexists ha
  have e₁ := hu μ hx.nonzero B (ha' false) (hc false)
  have e₂ := hu ν hy.nonzero B (ha' true) (hc true)
  apply reflect_order h.law hx.paths.weakData hy.paths.weakData
  filter_upwards [ho,e₁,e₂] with z hz h₁ h₂ t
  change (process _ (A false) t z).toMeasure ≤ (process _ (A true) t z).toMeasure
  rw [h₁,h₂]
  exact hz false true hle t

def GaussianComparison (γ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
    μ.toMeasure ≤ ν.toMeasure → Gaussian.Solution W γ μ X u → Gaussian.Solution W γ ν Y v → ∀ᵐ ω ∂Q, Ordered X Y ω

theorem gaussian_comparison_iff :
    GaussianComparison.{w} γ ↔ ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  constructor
  · intro hc μ _ S mS Q hQ G hG hC W X Y u v hx hy
    exact antisymm_order (hc W le_rfl hx hy) (hc W le_rfl hy hx)
  intro hu S mS P hP F hr hC W μ ν X Y u v hle hx hy
  let M := fun i : Bool => cond i ν μ
  let A := fun i : Bool => cond i Y X
  let f := fun i : Bool => cond i v u
  have ha : ∀ i, Gaussian.Solution W γ (M i) (A i) (f i) := by
    intro i
    cases i
    · exact hx
    exact hy
  obtain ⟨Q,hQ,V,C,b',h,_,ha',hc,ho⟩ := gaussian_coexists ha
  have e₁ := hu μ hx.nonzero V (ha' false) (hc false)
  have e₂ := hu ν hy.nonzero V (ha' true) (hc true)
  apply reflect_order h.law hx.paths.weakData hy.paths.weakData
  filter_upwards [ho,e₁,e₂] with z hz h₁ h₂ t
  change (process _ (A false) t z).toMeasure ≤ (process _ (A true) t z).toMeasure
  rw [h₁,h₂]
  exact hz false true hle t

def StableSchemeUnique (δ : Index) (b : Scheme δ.val) (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : MarkedPRM δ Q G)
    {X Y : Paths.Process S} {u v : Paths.Field S},
    MarkedPath D b γ μ X u → MarkedPath D b γ μ Y v → ∀ᵐ ω ∂Q, ∀ t, X t ω = Y t ω

def StableSchemeComparison (δ : Index) (b : Scheme δ.val) (γ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : MarkedPRM δ Q G)
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
    μ.toMeasure ≤ ν.toMeasure → MarkedPath D b γ μ X u → MarkedPath D b γ ν Y v → ∀ᵐ ω ∂Q, Ordered X Y ω

theorem stable_scheme_comparison_iff {b : Scheme δ.val} :
    StableSchemeComparison.{w} δ b γ ↔ ∀ μ : FiniteMeasure ℝ, StableSchemeUnique.{w} δ b γ μ := by
  constructor
  · intro hc μ S mS Q hQ G hG hC D X Y u v hx hy
    exact antisymm_order (hc D le_rfl hx hy) (hc D le_rfl hy hx)
  intro hu S mS P hP F hr hC D μ ν X Y u v hle hx hy
  let M := fun i : Bool => cond i ν μ
  let A := fun i : Bool => cond i Y X
  let f := fun i : Bool => cond i v u
  have ha : ∀ i, MarkedPath D b γ (M i) (A i) (f i) := by
    intro i
    cases i
    · exact hx
    exact hy
  obtain ⟨Q,hQ,B,C,b',h,_,_,ha',hc,ho⟩ := stable_coexists_scheme ha
  have e₁ := hu μ B (ha' false) (hc false)
  have e₂ := hu ν B (ha' true) (hc true)
  apply reflect_order h.law hx.data hy.data
  filter_upwards [ho,e₁,e₂] with z hz h₁ h₂ t
  change (process _ (A false) t z).toMeasure ≤ (process _ (A true) t z).toMeasure
  rw [h₁,h₂]
  exact hz false true hle t

def GaussianSchemeUnique (b : Scheme 2) (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
    {X Y : Paths.Process S} {u v : Paths.Field S},
    WhitePath W b γ μ X u → WhitePath W b γ μ Y v → ∀ᵐ ω ∂Q, ∀ t, X t ω = Y t ω

def GaussianSchemeComparison (b : Scheme 2) (γ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
    {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
    μ.toMeasure ≤ ν.toMeasure → WhitePath W b γ μ X u → WhitePath W b γ ν Y v → ∀ᵐ ω ∂Q, Ordered X Y ω

theorem gaussian_scheme_comparison_iff {b : Scheme 2} :
    GaussianSchemeComparison.{w} b γ ↔ ∀ μ : FiniteMeasure ℝ, GaussianSchemeUnique.{w} b γ μ := by
  constructor
  · intro hc μ S mS Q hQ G hG hC W X Y u v hx hy
    exact antisymm_order (hc W le_rfl hx hy) (hc W le_rfl hy hx)
  intro hu S mS P hP F hr hC W μ ν X Y u v hle hx hy
  let M := fun i : Bool => cond i ν μ
  let A := fun i : Bool => cond i Y X
  let f := fun i : Bool => cond i v u
  have ha : ∀ i, WhitePath W b γ (M i) (A i) (f i) := by
    intro i
    cases i
    · exact hx
    exact hy
  obtain ⟨Q,hQ,V,C,b',h,_,ha',hc,ho⟩ := gaussian_coexists_scheme ha
  have e₁ := hu μ V (ha' false) (hc false)
  have e₂ := hu ν V (ha' true) (hc true)
  apply reflect_order h.law hx.data hy.data
  filter_upwards [ho,e₁,e₂] with z hz h₁ h₂ t
  change (process _ (A false) t z).toMeasure ≤ (process _ (A true) t z).toMeasure
  rw [h₁,h₂]
  exact hz false true hle t

end SHEClosed.Actual.Inclusion
