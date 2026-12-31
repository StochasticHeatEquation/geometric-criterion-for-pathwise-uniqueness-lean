import L43.Full

/-! Direct localization from the actual pathwise square-integrable
representative, without a bound on either random mass. -/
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
variable [F.IsComplete P] [F.IsRightContinuous] {δ η : ℝ} {g : ScalarField Ω}


omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem energy_cover (hp : PredictableField F g) (hs : Square P T univ g) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (T : WithTop ℝ≥0) ≤ energyStop g k ω := by
  filter_upwards [pair_cover hp hp hs hs] with ω hw
  obtain ⟨k,hk⟩ := hw
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ((le_min_iff.mp hk).1).trans (energyStop_mono g hn ω)

omit [F.IsComplete P] in
theorem stopped_expected (hp : PredictableField F g) (T : ℝ≥0) (k : ℕ) :
    energy P T 0 (stopField (energyStop g k) g) ≠ ∞ := by
  have ht := hp.isStoppingTime_energyStop k
  rw [energy_power (hp.stopField ht)]
  have h : (∫⁻ _ : Ω, (k:ℝ≥0∞) ∂P) ≠ ∞ := by simp
  exact ne_top_of_le_ne_top h
    (lintegral_mono fun ω => stopped_power ht hp (n := k) le_rfl T ω)

def pathBudgets (hp : PredictableField F g) (hs : Square P T univ g)
    (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] G ω) : Budgets F P T G where
  Q k := slice (stopField (energyStop g k) g)
  τ := energyStop g
  stop := hp.isStoppingTime_energyStop
  cover := energy_cover hp hs
  same k := by
    filter_upwards [hg] with ω hw
    rw [spaceTime_eq] at hw ⊢
    filter_upwards [hw,ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p he ht' ht
    exact (show slice (stopField (energyStop g k) g) ω p = slice g ω p by
      simp only [slice,stopField,ite_eq_left (And.intro (Real.toNNReal_pos.mpr ht'.1) ht)]).trans he
  sq k := ⟨_,hp.stopField (hp.isStoppingTime_energyStop k),stopped_expected hp T k,
    ae_of_all _ fun _ => EventuallyEq.rfl⟩

include hc in
theorem of_predictable_input (hA : RestrictsHeat A) (hp : PredictableField F g)
    (hs : Square P T univ g) (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] G ω) :
    ∃ H, Built D hu hb A T c G H :=
  built_of_budgets D hu hb A hc (pathBudgets hp hs hg) hA

include hc in
theorem killed_caps_without_moments (V : Theory10.Window)
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}
    (hp : PredictableField F g) (hs : Square P T univ g)
    (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] (V.initial Wiener ξ + V.source Wiener q) ω) :
    ∃ H, Built D hu hb (killed V) T c (V.initial Wiener ξ + V.source Wiener q) H :=
  of_predictable_input D hu hb (killed V) hc (window_heat_restricts V Wiener Wiener_brownian)
    hp hs hg

include hc in
theorem free_caps_without_moments
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω × ℝ≥0 × ℝ → ℝ}
    (hp : PredictableField F g) (hs : Square P T univ g)
    (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] (startFlow ξ + sourceFlow q) ω) :
    ∃ H, Built D hu hb freeHeat T c (startFlow ξ + sourceFlow q) H :=
  of_predictable_input D hu hb freeHeat hc free_heat_restricts hp hs hg

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.killed_caps_without_moments
#print axioms Unified.Theory11.BandClosure.free_caps_without_moments
