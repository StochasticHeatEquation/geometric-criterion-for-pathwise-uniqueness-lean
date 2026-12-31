import L43.CutTable

/-! The single test identity for signed inputs yields the exact
post-noise / pre-table scalar reading on the actual physical band. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}
open Unified.Theory10.Window (slab lag)
variable {A : Heat}

include hu hc in
theorem prior_scalar {φ : ST → ℝ} (hd : 0 < δ) (hS : S ≤ T)
    (h : beforeTest S φ) (hf : Measurable φ) (hb' : ∀ x, ‖φ x‖ ≤ 1)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω)
    (hm : Measurable (deposit c u ω))
    (hi : IntegrableOn (deposit c u ω) (active T U δ M) (D.N ω))
    (eq :
      let μ := combined ((D.N ω).restrict (active T U δ M)) (extras T I ω)
      let f := tagged (deposit c u ω)
      let k := fun x => rate a δ L * vecTest u ω x - charge a δ c u ω x
      let ψ := damped (rate a δ L) S φ
      testTotal (ξ ω) T μ f 0 φ - (∫ x, charge a δ c u ω x * φ x ∂box T univ) =
        testTotal (ξ ω) T μ f 0 ψ + ∫ x, k x * ψ x ∂box T univ) :
    rawRead D S U δ M φ c u (priorInput S ξ I φ) ω =
      priorDamped D S U δ M L c u ξ I (damped (rate a δ L) S φ) ω := by
  dsimp only at eq
  let d := rate a δ L
  let ψ := damped d S φ
  have hd' := (rate_pos a hd hc.nonneg).le
  rw [tagged_test hu hS h hf hb' hm hi hd ξ I,charge_read hu hc a δ hS h,
    tagged_test hu hS (h.damp _) (damped_meas _ _ hf) (damped_bound hd' S hb') hm hi hd ξ I,
    cut_box _ hS (h.damp _)] at eq
  have hg : (∫ p in Ioc 0 S ×ˢ U ×ˢ Ioc δ M,
      p.2.2 * weighted c u φ ω (p.1,p.2.1) ∂D.N ω) =
      markRead (D.N ω) S U δ M c u ω φ := by
    apply integral_congr_ae
    filter_upwards with p
    simp only [markTest,deposit,Theory10.weighted,scalarRead,Theory10.backward,smul_eq_mul,mul_assoc]
  have hr : (∫ x, (rate a δ L * vecTest u ω x - charge a δ c u ω x) *
      damped (rate a δ L) S φ x ∂box S univ) = residual a δ L S c u ω ψ := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [charge,remainder,rebate,ψ,d]
    ring
  rw [hr] at eq
  have he := cut_extra h hS I ω d
  unfold rawRead priorDamped
  rw [hg]
  change startRead ξ φ ω + extraRead S I ω φ + _ - _ =
    startRead ξ ψ ω + extraRead S I ω ψ + markRead _ _ _ _ _ _ _ _ ψ + residual _ _ _ _ _ _ _ ψ
  dsimp only [ψ,d] at *
  linarith only [eq,he]

end Unified.Theory11.BandClosure
