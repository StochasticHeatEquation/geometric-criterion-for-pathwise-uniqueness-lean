import L43.Budget

/-! The two concrete heat semigroups. The initial condition and the
whole insertion table are on the given space with no law restrictions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)

abbrev killed (V : Theory10.Window) := (V.pathDensity Wiener Wiener_brownian).heat

theorem killed_impulse_input (hξ : Measurable[F 0] ξ) :
    ∃ g : ScalarField Ω, PredictableField F g ∧ ∀ T : ℝ≥0, ∀ ω,
      slice g ω =ᵐ[Clock.spaceTime T] beforeInput I (V.initial Wiener ξ) (V.impulse Wiener) ω ∧
      ⇑(output (killed V) I ξ T ω) =ᵐ[Clock.spaceTime T] slice g ω ∧
      (∀ S ≤ T, past S (output (killed V) I ξ T ω) = output (killed V) I ξ S ω) ∧
      ‖output (killed V) I ξ T ω‖ ≤
        heatNorm T * (((ξ ω).mass + ∑ i, (I.mass i ω).mass : ℝ≥0) : ℝ) := by
  refine ⟨forcing I (V.density Wiener) ξ,forcing_pred I _ (V.density_meas Wiener) hξ,?_⟩
  intro T ω
  have e := forcing_eq I (V.density Wiener) ξ T ω
  exact ⟨e,(output_eq (killed V) I _ (V.density_meas Wiener) (killed_atom V) ξ T ω).trans e.symm,
    fun _ hS => output_prefix (killed V) I (window_heat_restricts V Wiener Wiener_brownian) hS ξ ω,
    output_norm (killed V) I ξ T ω⟩

theorem killed_impulse_budget (hξ : Measurable[F 0] ξ) (T : ℝ≥0) (r b : ℝ≥0) :
    ∃ g : ScalarField Ω, PredictableField F g ∧ energy P T 0 g ≠ ∞ ∧
      ∀ S ≤ T, ∀ ω, slice g ω =ᵐ[Clock.spaceTime S]
        beforeInput (I.limit b) (V.initial Wiener (clip ξ r)) (V.impulse Wiener) ω :=
  ⟨forcing (I.limit b) (V.density Wiener) (clip ξ r),
    forcing_pred _ _ (V.density_meas Wiener) (clip_meas hξ r),
    budget_energy (killed V) I _ (V.density_meas Wiener) (killed_atom V) ξ T r b,
    fun S _ => forcing_eq _ _ _ S⟩

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hm hc in
theorem killed_insert_unlocalize (hξ : Measurable[F 0] ξ) (T : ℝ≥0) :
    ∃ v, AllBands D (killed V) T U M c v
      (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener)) :=
  all_bands D hu hb hm (killed V) hc
    (insertBudgets (killed V) I _ (V.density_meas Wiener) (killed_atom V) hξ T)
    (window_heat_restricts V Wiener Wiener_brownian)

include hu hb hm hc in
theorem free_insert_unlocalize (hξ : Measurable[F 0] ξ) (T : ℝ≥0) :
    ∃ v, AllBands D freeHeat T U M c v (beforeInput I (startFlow ξ) impulseFlow) :=
  all_bands D hu hb hm freeHeat hc (insertBudgets freeHeat I freeK free_meas free_atom hξ T)
    free_heat_restricts

include hu hb hc in
theorem killed_insert_caps_without_moments (hξ : Measurable[F 0] ξ) (T : ℝ≥0) :
    ∃ H : ℕ → ScalarField Ω, ∀ i : ℕ, AllBands D (killed V) T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener)) :=
  caps_without_moments D hu hb (killed V) hc
    (insertBudgets (killed V) I _ (V.density_meas Wiener) (killed_atom V) hξ T)
    (window_heat_restricts V Wiener Wiener_brownian)

include hu hb hc in
theorem free_insert_caps_without_moments (hξ : Measurable[F 0] ξ) (T : ℝ≥0) :
    ∃ H : ℕ → ScalarField Ω, ∀ i : ℕ, AllBands D freeHeat T U (i+1 : ℝ) c (H i)
      (beforeInput I (startFlow ξ) impulseFlow) :=
  caps_without_moments D hu hb freeHeat hc
    (insertBudgets freeHeat I freeK free_meas free_atom hξ T) free_heat_restricts

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.killed_impulse_input
#print axioms Unified.Theory11.BandClosure.killed_impulse_budget
#print axioms Unified.Theory11.BandClosure.killed_insert_caps_without_moments
#print axioms Unified.Theory11.BandClosure.free_insert_caps_without_moments
