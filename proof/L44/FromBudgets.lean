import L44.Physical
import L43.Release

/-! Eliminate both abstract cap families with the live L43 theorem.
The only data needed for the budgets are square-integrable predictable
versions of the two clipped inhomogeneous heat flows. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}


open Unified.Theory11.BandClosure

def InputSquare (F : Filtration ℝ≥0 m) (P : Measure Ω) (T : ℝ≥0)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  ∃ g : ℝ≥0 → Ω → ℝ → ℝ, PredictableField F g ∧
    Unified.LinearInputs16.energy P T 0 g ≠ ∞ ∧
    ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] G ω

def BoundedFlows (F : Filtration ℝ≥0 m) (P : Measure Ω) (I : ℝ × ℝ) (T : ℝ≥0) : Prop :=
  ∀ (ξ ν : Law Ω) (q r : Emission Ω), PairData F P I T ξ ν q r →
    ∀ k : ℕ, Limited P T k ξ q → Limited P T k ν r →
      InputSquare F P T ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q) ∧
      InputSquare F P T (startFlow ν + sourceFlow r)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem budgets (data : PairData F P I T ξ ν q r) (hf : BoundedFlows F P I T) :
    Nonempty (Budgets F P T
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q)) ∧
    Nonempty (Budgets F P T (startFlow ν + sourceFlow r)) := by
  let σ (k : ℕ) (ω : Ω) := (common T ξ ν r k ω : WithTop ℝ≥0)
  have h (k : ℕ) := hf _ _ _ _ (layer_data data k) k (bounded_pair data k).1 (bounded_pair data k).2
  have cov : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (T : WithTop ℝ≥0) ≤ σ k ω :=
    (exhaust data).mono fun ω hw => hw.mono fun _ hk => WithTop.coe_le_coe.mpr hk.2.ge
  refine ⟨⟨⟨fun k => (openInterval I).initial Wiener (trim (safe ξ ν k) ξ) +
      (openInterval I).source Wiener (clip (common T ξ ν r k) q), σ, common_stop data,
        cov,?_,fun k => (h k).1⟩⟩,
    ⟨⟨fun k => startFlow (trim (safe ξ ν k) ν) + sourceFlow (clip (common T ξ ν r k) r),
        σ,common_stop data,cov,?_,fun k => (h k).2⟩⟩⟩
  · exact fun k => ae_of_all _ fun ω => (input_equal I T T ξ ν r k ξ q).mono fun _ e hs =>
      (e ω (WithTop.coe_le_coe.mp hs)).1
  exact fun k => ae_of_all _ fun ω => (input_equal I T T ξ ν r k ν r).mono fun _ e hs =>
    (e ω (WithTop.coe_le_coe.mp hs)).2

include hu hb hc in
theorem chain_budget {A : Heat} {G : Ω → ℝ × ℝ → ℝ} (hA : RestrictsHeat A)
    (B : Budgets F P T G) :
    Solvable D A T U c G ∧ ∃ K, BandLimits D A T U c G K ∧ Chain D A T U c G K := by
  have s : Solvable D A T U c G :=
    fun _ _ hd hm => glue D hu hb (hd.trans hm) A hc B hA hd.le
  obtain ⟨K,hK⟩ := caps_without_moments D hu hb A hc B hA
  have h : BandLimits D A T U c G K :=
    fun i ε he g hg => (hK i).2.2 ε g he.1 (fun j => (he.2.1 j).le) he.2.2 hg
  exact ⟨s,K,h,chain_of_limits D s (fun i => (hK i).1) h⟩

include hu hb hc in
theorem limits_of_flows (data : PairData F P I T ξ ν q r) (hf : BoundedFlows F P I T) :
    Limits D I T U c ξ ν q r := by
  obtain ⟨⟨A⟩,⟨B⟩⟩ := budgets data hf
  obtain ⟨s,K,h,_⟩ := chain_budget D hu hb hc (stable_heat_restricts (some I)) A
  obtain ⟨_,H,_,f⟩ := chain_budget D hu hb hc free_heat_restricts B
  exact ⟨s,⟨K,h⟩,H,f.bands⟩

end Unified.DotTakeover.L44
