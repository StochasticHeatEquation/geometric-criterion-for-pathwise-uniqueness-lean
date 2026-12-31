import GridGlobal

/-! Countably many starts and all meshes with one W, and one process for all
horizons. The subsequence and in-probability statements use the actual
piecewise-constant random measures. No mesh law is input to these results. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30
open Couple
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ} {T ξ γ : ℝ}
    {ι : Type*} [Countable ι] {μ₀ : ι → FiniteMeasure ℝ}
    {X J : ι → Lattice Ω}

theorem global_unique (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {A B K L : ℝ≥0 → Ω → sites n → ℝ}
    (a : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ A K)
    (b : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ B L) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω := by
  have h (k) := site_pathwise_unique hn (horizon_pos k).le hξ hg hg'
    (a _ (horizon_pos k).le) (b _ (horizon_pos k).le)
  filter_upwards [ae_all_iff.mpr h] with ω hw
  intro t
  obtain ⟨k,hk⟩ := horizon_cofinal t
  exact hw k t hk.le

omit [Countable ι] in
def CommonSites (W : WhiteNoise P F) (μ₀ : ι → FiniteMeasure ℝ) (ξ γ : ℝ)
    (X J : ι → Lattice Ω) : Prop :=
  ∀ i k, ∀ T : ℝ, 0 ≤ T → SiteEquation W (μ₀ i) T ξ γ (X i k) (J i k)

omit [Countable ι] in
theorem common_exists (W : WhiteNoise P F) (μ₀ : ι → FiniteMeasure ℝ)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ X J, CommonSites W μ₀ ξ γ X J := by
  choose Y K h using fun i k => global_exists W (μ₀ i) (Nat.succ_pos (k+1)) hξ hg hg'
  exact ⟨Y,K,h⟩

theorem common_order (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (d : CommonSites W μ₀ ξ γ X J) :
    ∀ᵐ ω ∂P, ∀ k t i, (∀ j, 0 ≤ X i k t ω j) ∧
      ∀ i', (∀ j, seed (k+2) (μ₀ i) j ≤ seed (k+2) (μ₀ i') j) →
        ∀ j, X i k t ω j ≤ X i' k t ω j := by
  have h (r) := ordered_family (μ₀ := μ₀) (U := X) (V := J)
    (horizon_pos r).le hξ hg hg' (fun i k => d i k _ (horizon_pos r).le)
  filter_upwards [ae_all_iff.mpr h] with ω hw
  intro k t i
  obtain ⟨r,hr⟩ := horizon_cofinal t
  exact hw r k t hr.le i

theorem white_lattice_pass (W : WhiteNoise P F) (μ₀ : ι → FiniteMeasure ℝ)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ X J, CommonSites W μ₀ ξ γ X J ∧
      (∀ᵐ ω ∂P, ∀ k t i, (∀ j, 0 ≤ X i k t ω j) ∧
        ∀ i', (∀ j, seed (k+2) (μ₀ i) j ≤ seed (k+2) (μ₀ i') j) →
          ∀ j, X i k t ω j ≤ X i' k t ω j) ∧
      ∀ (N : ι → Paths.Process Ω) (v : ι → Paths.Field Ω),
        (∀ i, WhiteEquation W (shifted Set.univ ξ γ) (μ₀ i) (N i) (v i)) →
        ∀ T : ℝ, 0 < T →
        (∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
          Tendsto (fun k i => cellMeasure (Nat.succ_pos (s (r k)+1))
            (X i (s (r k)) T.toNNReal ω)) atTop (𝓝 (fun i => N i T.toNNReal ω))) ∧
        (∀ {E : Type} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E}, Continuous ψ →
          TendstoInMeasure P
            (fun k ω => ψ (fun i => cellMeasure (Nat.succ_pos (k+1)) (X i k T.toNNReal ω)))
            atTop (fun ω => ψ (fun i => N i T.toNNReal ω))) := by
  obtain ⟨A,K,d⟩ := common_exists W μ₀ hξ hg hg'
  refine ⟨A,K,d,common_order hξ hg hg' d,?_⟩
  intro N v hN T ht
  have h := fun i k => d i k T ht.le
  exact ⟨ordered_site_subseq (X := A) (J := K) ht hξ hg hg' h hN,
    fun {_} _ {_} hc => site_pass_without_hp (X := A) (J := K) ht hξ hg hg' h hN hc⟩

theorem white_continuum {ν₀ ν : FiniteMeasure ℝ} {U V : Paths.Process Ω}
    {u v : Paths.Field Ω} (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : WhiteEquation W (shifted Set.univ ξ γ) (ν₀+ν) U u)
    (hv : WhiteEquation W (shifted Set.univ ξ γ) ν₀ V v)
    (hs : ∀ k : ℕ, ∀ A B K L : ℝ≥0 → Ω → sites (k+2) → ℝ,
      (∀ t : ℝ, 0 ≤ t → SiteEquation W (ν₀+ν : FiniteMeasure ℝ) t ξ γ A K) →
      (∀ t : ℝ, 0 ≤ t → SiteEquation W ν₀ t ξ γ B L) →
      CellSign P ν T (A T.toNNReal) (B T.toNNReal))
    (g : ℝ →ᵇ ℝ) (hgn : ∀ x, 0 ≤ g x)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ x, 0 ≤ ψ x) (hd : Decreases ψ) :
    Integrable (fun ω => increment g (U T.toNNReal ω) (V T.toNNReal ω) * ψ (V T.toNNReal ω)) P ∧
    (∫ ω, increment g (U T.toNNReal ω) (V T.toNNReal ω) * ψ (V T.toNNReal ω) ∂P) ≤
      (∫ y, ∫ x, heatKernel T (x-y) * g x ∂volume ∂ν.toMeasure) *
        ∫ ω, ψ (V T.toNNReal ω) ∂P := by
  choose A K a using fun k => global_exists W (ν₀+ν : FiniteMeasure ℝ)
    (Nat.succ_pos (k+1)) hξ hg hg'
  choose B L b using fun k => global_exists W ν₀ (Nat.succ_pos (k+1)) hξ hg hg'
  exact gaussian_continuum (X := A) (Y := B) (J := K) (K := L) ht hξ hg hg'
    (fun k => a k T ht.le) (fun k => b k T ht.le) hu hv
    (fun k => hs k _ _ _ _ (a k) (b k)) g hgn ψ hp hd

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.global_unique
#print axioms Unified.Theory12.DC30.global_unique
#check Unified.Theory12.DC30.white_lattice_pass
#print axioms Unified.Theory12.DC30.white_lattice_pass
#check Unified.Theory12.DC30.white_continuum
#print axioms Unified.Theory12.DC30.white_continuum
