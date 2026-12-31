import TransportCell

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} {V : WhiteNoise Q G}
    {M : Model (sites n)} {Y : ℝ≥0 → Λ → State (sites n)}
    {R : ℝ≥0 → NoiseRecord → State (sites n)}

variable [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {X J : ℝ≥0 → Ω → sites n → ℝ} {K : ℝ≥0 → Λ → sites n → ℝ}

omit [F.IsRightContinuous] in
theorem brownian_grid_equal (W : WhiteNoise P F)
    {A B : ℝ≥0 → Ω → State (sites n)}
    (a : GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 A)
    (b : GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 B)
    (e : A 0 =ᵐ[P] B 0) : ∀ᵐ ω ∂P, ∀ s, A s ω = B s ω := by
  obtain ⟨L,hL⟩ := M.lip
  have ord {U Z : ℝ≥0 → Ω → State (sites n)}
      (u : GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 U)
      (v : GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 Z)
      (h : U 0 =ᵐ[P] Z 0) : ∀ᵐ ω ∂P, ∀ t i, U t ω i ≤ Z t ω i :=
    common_cell_order (fun j => actual_brownian W M j) M.hl (Unified.Theory11.e_nonneg M)
      M.nonneg hL (fun _ _ => le_rfl) (fun _ => measurable_const)
      (fun _ => ⟨0,fun _ => le_rfl⟩) u v (h.mono fun ω hw i => (congrFun hw i).le)
  filter_upwards [ord a b e,ord b a e.symm] with ω hu hv s
  exact funext fun i => le_antisymm (hu s i) (hv s i)

theorem white_cross_law {x : State (sites n)}
    (a : cellEquation (.white W) M x X) (b : cellEquation (.white V) M x Y) :
    P.map (fun ω t => X t ω) = Q.map (fun z t => Y t z) := by
  change (∀ᵐ ω ∂P, X 0 ω = x) ∧
    (∀ j t, Measurable[aug P (W.rawFiltration t)] (fun ω => X t ω j)) ∧
    GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 X at a
  change (∀ᵐ z ∂Q, Y 0 z = x) ∧
    (∀ j t, Measurable[aug Q (V.rawFiltration t)] (fun z => Y t z j)) ∧
    GaussianGridSolution Q G (brownian V M) M.l M.e M.b 0 Y at b
  obtain ⟨R,hm,hc,he⟩ := path_factor V b.2.1 b.2.2.cont
  let Z (s : ℝ≥0) (ω : Ω) := R s (totalWhite W ω)
  have d : GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 Z :=
    ⟨transfer_adapted W V hm he b.2.1,ae_of_all _ fun _ => hc _,transfer_integral W V hm hc he b.2.2⟩
  have hz : ∀ᵐ ω ∂P, Z 0 ω = x := by
    apply equal_white_ae W V (p := fun w => R 0 w = x)
      (measurableSet_eq_fun (hm _) measurable_const)
    filter_upwards [he,b.1] with z hv h0
    exact (hv 0).symm.trans h0
  have h := brownian_grid_equal W a.2.2 d
    ((a.1.and hz).mono fun ω e => e.1.trans e.2.symm)
  let f := fun w s => R s w
  have mf : Measurable f := Measurable.of_eval hm
  calc
    _ = P.map (f ∘ totalWhite W) := Measure.map_congr (h.mono fun ω hw => funext hw)
    _ = Q.map (f ∘ totalWhite V) := by
      rw [← Measure.map_map mf (total_meas W),← Measure.map_map mf (total_meas V),total_law W V]
    _ = _ := Measure.map_congr (he.mono fun z e => (funext e).symm)

theorem site_unique_law {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (a : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J)
    (b : ∀ T : ℝ, 0 ≤ T → SiteEquation V ν T ξ γ Y K) (e : seed n μ = seed n ν) :
    P.map (fun ω t => X t ω) = Q.map (fun z t => Y t z) := by
  have h := white_cell hn hξ hg hg' a
  rw [e] at h
  exact white_cross_law h (white_cell hn hξ hg hg' b)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.brownian_grid_equal
#print axioms Unified.Theory12.DC30.brownian_grid_equal
#check Unified.Theory12.DC30.white_cross_law
#print axioms Unified.Theory12.DC30.white_cross_law
#check Unified.Theory12.DC30.site_unique_law
#print axioms Unified.Theory12.DC30.site_unique_law
