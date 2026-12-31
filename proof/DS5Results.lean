import DS5Bridge

/-! The two local conditional source estimates from ordinary-law paths.
    All field, driver and regularization choices follow the constants. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Topology Unified Unified.Stable SheTheorem
open DS5.Box DS5.Moments DS5.Gauss DS5.Mass
open Unified.Couple (whiteCode)
open scoped NNReal ENNReal
namespace DS5.Results
set_option maxHeartbeats 1600000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {γ q K L : ℝ}

theorem stable_local [F.IsComplete P] (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val) (hk : 0 ≤ K) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : MarkedPRM a P F) (g : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω) (ξ : ℝ),
      0 < ξ → ξ ≤ ξ₀ → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
      ∀ Y : Paths.Process Ω, Adapted F Y →
        (∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) → Paths.RepresentsLeft P Y u →
        Paths.PredictableField F.predictable u → Bridge P Y → Clock P F g Y γ q K →
      let S := marked D ε ξ γ u
      Measurable S ∧ (∀ ω, IsFiniteMeasure (S ω)) ∧
      Bounds P F q c C (fun ω => (S ω).real B) := by
  obtain ⟨ξ₀,h0,hl⟩ := stable_moments (P:=P) (F:=F) a hL hg hg' hj hq hk
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [hl] with ε he
  obtain ⟨hp,c,C,hc,hC,h⟩ := he
  refine ⟨hp,c,C,hc,hC,?_⟩
  intro D g u ξ hx hs hb Y ma hd hl hu hbridge hclock
  exact h D g u ξ hx hs hb hu (ordinary_poles ma hd hl hu hbridge hclock)

theorem gaussian_local (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) (hk : 0 ≤ K) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ)
        (V : Paths.Field Starting) (ξ : ℝ),
        0 < ξ → ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Measurable (fld V) →
        let u := fun t ω y => V t (g ω,whiteCode W ω) y
        let v := fun t ω y => V t (g ω,shiftedCode W ω) y
        ∀ Y : Paths.Process Ω, Adapted F Y →
        (∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) → Paths.RepresentsLeft P Y u →
        Paths.PredictableField F.predictable u → Bridge P Y → Clock P F g Y γ q K →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld v (ω,p)) →
        let S := white ξ γ v
        Measurable S ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B) := by
  obtain ⟨ξ₀,c,C,h0,hc,hC,h⟩ := code_moments (P:=P) (F:=F) hL hg hg' hj hq hk
  refine ⟨ξ₀,c,C,h0,hc,hC,?_⟩
  intro W g V ξ hp hl mg hb hm u v Y ma hd hdens hu hbridge hclock ho
  exact h W g V ξ hp hl mg hb hm hu (ordinary_poles ma hd hdens hu hbridge hclock) ho

#print axioms stable_local
#print axioms gaussian_local
end DS5.Results
