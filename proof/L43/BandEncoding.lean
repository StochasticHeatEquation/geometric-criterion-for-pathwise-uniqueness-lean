import L43.TaggedTable

/-! For the field and each bounded test the auxiliary tagged measure
represents exactly the original raw band plus the actual finite table. -/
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

variable {θ : ℝ} {N : Measure Point} {g : Point → ℝ}

theorem combined_birth [IsFiniteMeasure N]
    (hk : Rows (box T univ) θ (Unified.DotTakeover.L44.spread K d))
    (hg : Measurable g) (hi : Integrable g N) (ha : ∀ᵐ p ∂N, p.2.2 ≠ 0)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) :
    ∀ᵐ z ∂box T univ,
      birthTotal (ξ ω) T (combined N (extras T I ω)) (tagged g) 0 K d z =
        tableInput K d T ξ I ω z +
          act N (fun p => Unified.DotTakeover.L44.spread K d (stamp p)) g z := by
  have hN := combined_finite (N := N) (extras T I ω)
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  have h₁ := ((hk.pull hm).prod (tagged_mem (extras T I ω) hg hi ha)).prod_left_ae
  have h₂ := (hk.prod (integrable_const (μ := (extras T I ω).toMeasure) (1:ℝ))).prod_left_ae
  filter_upwards [h₁,h₂] with z hx hy
  have hv : Integrable (fun x => Unified.DotTakeover.L44.spread K d x z)
      (extras T I ω).toMeasure := by simpa only [one_mul] using hy
  have h := combined_read (φ := fun x => Unified.DotTakeover.L44.spread K d x z) ha hx
  rw [extras_read hv] at h
  simp only [birthTotal,act,Pi.zero_apply,zero_mul,integral_zero,add_zero,tableInput,born,
    one_mul,impulseTest,massRead] at h ⊢
  rw [h]
  ring

theorem combined_test {φ : ST → ℝ} (hφ : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1)
    (hg : Measurable g) (hi : Integrable g N) (ha : ∀ᵐ p ∂N, p.2.2 ≠ 0)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (T : ℝ≥0) (ω : Ω) :
    testTotal (ξ ω) T (combined N (extras T I ω)) (tagged g) 0 φ =
      testTotal (ξ ω) T N g 0 φ + ∑ i, if I.time i ω < (T : WithTop ℝ≥0) then
        impulseTest φ (I.time i ω) (I.mass i ω) else 0 := by
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  have hx := (tagged_mem (extras T I ω) hg hi ha).mul_bdd
    (hφ.comp hm).aestronglyMeasurable (ae_of_all _ fun p => hb (stamp p))
  have hy : Integrable φ (extras T I ω).toMeasure :=
    Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hb)
  unfold testTotal
  rw [combined_read (φ := φ) ha hx,extras_read hy]
  ring

end Unified.Theory11.BandClosure
