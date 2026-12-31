import Unified.DotTakeover.G04Laplace.G04ForwardFixedActualR1
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {v : Paths.Field E} {σ η : E → WithTop ℝ≥0} {R T r : ℝ≥0}
    {B : Set Ω} {α j q L h γ ε C : ℝ} {b : Branch} {f₀ : ℝ → ℝ} {J : E → List Hit}
    {μ : Iterate.Space} {ν₀ : FiniteMeasure ℝ} [G.IsRightContinuous] [G.IsComplete Q]

theorem stateExpectation_cap (A : Set E) (X₀ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ) :
    stateExpectation P Q B A h X₀ V₀ ≤ Q A := by
  unfold stateExpectation
  calc
    _ ≤ ∫⁻ ζ in A, (1:ℝ≥0∞) ∂Q := by
      apply lintegral_mono
      intro ζ
      refine (lintegral_mono (fun ω => laplacePair_le_one h (X₀ ω) (V₀ ζ))).trans ?_
      rw [lintegral_const,one_mul]
      exact ((Measure.le_iff.mp (Measure.restrict_le_self (s:=B) (μ:=P))) univ MeasurableSet.univ).trans_eq measure_univ
    _ = Q A := by rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem stateExpectation_split {A : Set E} (hA : MeasurableSet A)
    (X₀ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ) :
    stateExpectation P Q B univ h X₀ V₀ =
      stateExpectation P Q B A h X₀ V₀ + stateExpectation P Q B Aᶜ h X₀ V₀ := by
  unfold stateExpectation
  rw [Measure.restrict_univ]
  have he := lintegral_add_measure (μ:=Q.restrict A) (ν:=Q.restrict Aᶜ)
    (f:=fun ζ => ∫⁻ ω in B, laplacePair h (X₀ ω) (V₀ ζ) ∂P)
  rw [Measure.restrict_add_restrict_compl hA] at he
  exact he

/-- Fixed-h comparison retains one, not two, probabilities for the
actual first crossing, including possible initial death. -/
theorem grid_limit_crossing_bound (hσ : IsStoppingTime G σ)
    (hD : Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b α ε h i) atTop
      (𝓝 (∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ α v σ T ζ ∂Q)))
    (hF : Tendsto (fun n => ∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) α j h i) atTop
      (𝓝 (∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R α j h s)))
    (he : ∀ n : ℕ, gridState P Q B X V σ R (mesh T n) h 0 +
      (∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b α ε h i) =
      gridState P Q B X V σ R (mesh T n) h (n+1) +
        (∑ i ∈ Finset.range (n+1), gridCross P Q B X V σ T R (mesh T n) h i) +
        (∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) α j h i)) :
    let A₀ := stateExpectation P Q B univ h (X R) (V 0)
    let A₁ := stateExpectation P Q B (aliveEvent σ T) h (X (R-T)) (V T)
    let D := ∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ α v σ T ζ ∂Q
    let F' := ∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R α j h s
    A₀+D ≤ A₁+F'+Q (aliveEvent σ T)ᶜ ∧ A₁+F' ≤ A₀+D := by
  intro A₀ A₁ D F'
  let A := stateExpectation P Q B (aliveEvent σ 0) h (X R) (V 0)
  let Dn (n : ℕ) := ∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b α ε h i
  let Fn (n : ℕ) := ∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) α j h i
  let Cn (n : ℕ) := ∑ i ∈ Finset.range (n+1), gridCross P Q B X V σ T R (mesh T n) h i
  have he' (n : ℕ) : A + Dn n = A₁+Cn n+Fn n := by
    simpa only [gridState,mesh_zero,mesh_end,tsub_zero,A,A₁,Dn,Cn,Fn] using he n
  have hA := G.le 0 _ (aliveEvent_meas hσ 0)
  have hs := stateExpectation_split (P:=P) (Q:=Q) (B:=B) (h:=h) hA (X R) (V 0)
  have ha : A ≤ A₀ := by
    change A ≤ stateExpectation P Q B univ h (X R) (V 0)
    rw [hs]
    exact le_self_add
  have ha' : A₀ ≤ A + Q (aliveEvent σ 0)ᶜ := by
    change stateExpectation P Q B univ h (X R) (V 0) ≤ _
    rw [hs]
    gcongr
    exact stateExpectation_cap _ _ _
  have hb (n : ℕ) : Q (aliveEvent σ 0)ᶜ + Cn n ≤ Q (aliveEvent σ T)ᶜ := by
    simpa only [Cn,mesh_zero,mesh_end] using grid_cross_budget (P:=P) (Q:=Q) (B:=B) (X:=X) (V:=V)
      (T:=T) (R:=R) hσ (mesh T n) (mesh_mono T n) h (n+1)
  have hle (n : ℕ) : A₀+Dn n ≤ A₁+Fn n+Q (aliveEvent σ T)ᶜ := by
    calc
      _ ≤ (A + Q (aliveEvent σ 0)ᶜ)+Dn n := by gcongr
      _ = (A+Dn n)+Q (aliveEvent σ 0)ᶜ := by ac_rfl
      _ = (A₁+Fn n)+(Q (aliveEvent σ 0)ᶜ+Cn n) := by rw [he']; ac_rfl
      _ ≤ _ := by gcongr; exact hb n
  have hge (n : ℕ) : A₁+Fn n ≤ A₀+Dn n := by
    calc
      _ ≤ A₁+Fn n+Cn n := le_self_add
      _ = A+Dn n := by rw [he']; ac_rfl
      _ ≤ _ := by gcongr
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.add hD)
    ((tendsto_const_nhds.add hF).add tendsto_const_nhds) (Eventually.of_forall hle),
    le_of_tendsto_of_tendsto (tendsto_const_nhds.add hF)
      (tendsto_const_nhds.add hD) (Eventually.of_forall hge)⟩

end G04.Dual.Grid
#print axioms G04.Dual.Grid.stateExpectation_cap
#print axioms G04.Dual.Grid.stateExpectation_split
#print axioms G04.Dual.Grid.grid_limit_crossing_bound
