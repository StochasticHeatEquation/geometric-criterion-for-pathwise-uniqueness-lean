import Unified.Hit27.HitPower27
import Unified.Hit27.HitTail27

/- Actual upstream interface. Relative short-Laplace at arbitrary base
   retains a product hypothesis. At zero, coupling the inner and full
   starts gives the complete loss bound directly. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30 Local16
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)
open Unified.Local17.Physical (powerIndex)
open HitLimit27 (Exhausts power_limit)
universe w
set_option maxHeartbeats 1800000
variable {α γ : ℝ}

structure L30Inputs (Q : ℕ → ℝ≥0 → Terminal) (α γ : ℝ) : Prop where
  probability : ∀ n t μ, IsProbabilityMeasure (Q n t μ)
  power : ∀ t : ℝ≥0, 0 < t → PowerLimit.{w} (fun n => Q n t) α γ t
  mean : ∀ n t, 0 < t → OrdinaryMean (Q n t) t
  decreases : ∀ n t f L, Test f L → Decreases (value (Q n t) f)
  comparison : ∀ n t, 0 < t → ∀ f L, Test f L → ExteriorComparison (Q n t) f t

theorem ordinary_inputs {Ξ : ℕ → Type w} [m : ∀ n, MeasurableSpace (Ξ n)]
    {P : ∀ n, Measure (Ξ n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (m n)} [hF : ∀ n, (F n).IsComplete (P n)]
    [hR : ∀ n, (F n).IsRightContinuous]
    {D : ∀ n, Driver (P n) (F n) α} {B : ℕ → Fixed α} {ν : ℕ → State}
    {U : ∀ n, Paths.Process (Ξ n)} {y : ∀ n, Paths.Field (Ξ n)}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hb : Exhausts B)
    (h : ∀ n, SchemePath (D n) (B n).scheme γ (ν n) (U n) (y n)) :
    ∃ Q : ℕ → ℝ≥0 → Terminal, (∀ n, Actual (D n) (B n) γ (U n) (Q n)) ∧
      L30Inputs.{w} Q α γ := by
  obtain ⟨Q,haq,hp,hm,hd⟩ := ordinary_sequence (D := D) (B := B) h
  refine ⟨Q,haq,hp,?_,hm,hd,fun n _ ht f L hf => actual_comparison (haq n) hf ht⟩
  intro t ht
  have hlim := power_limit (D := D) (Q := Q) ha hg hb (fun n => (haq n).realization)
    (v := (t:ℝ)) (by exact_mod_cast ht)
  simpa only [Real.toNNReal_coe] using hlim

theorem on_driver {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (d : Driver P F α) (b : Fixed α) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (μ : State) :
    ∃ (U : Paths.Process Ω) (y : Paths.Field Ω), SchemePath d b.scheme γ μ U y := by
  have had : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  cases d with
  | white W =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_,H⟩ := Local16.Strong.white_on_every_input.{w} b had
    exact ⟨_,_,((H W).2 μ).1⟩
  | @marked δ N =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_,H⟩ := Local16.Strong.marked_on_every_input.{w} δ b had
    exact ⟨_,_,((H N).2 μ).1⟩

/-- A driver and ordinary coefficients suffice to construct the input
   for the compact-loss theorem, even without a prescribed solution. -/
theorem driver_inputs {Ξ : ℕ → Type w} [m : ∀ n, MeasurableSpace (Ξ n)]
    {P : ∀ n, Measure (Ξ n)} [hP : ∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (m n)} [hF : ∀ n, (F n).IsComplete (P n)]
    [hR : ∀ n, (F n).IsRightContinuous]
    {D : ∀ n, Driver (P n) (F n) α} {B : ℕ → Fixed α}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hb : Exhausts B) :
    ∃ Q : ℕ → ℝ≥0 → Terminal,
      (∀ n, Realized (D n) (B n) γ (Q n)) ∧ L30Inputs.{w} Q α γ := by
  choose U y h using fun n => on_driver (D n) (B n) ha hg 0
  obtain ⟨Q,hq,hp⟩ := ordinary_inputs (D := D) (B := B) (ν := fun _ => 0)
    (U := U) (y := y) ha hg hb h
  exact ⟨Q,fun n => (hq n).realization,hp⟩

theorem short_from_inputs (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ → ℝ≥0 → Terminal, L30Inputs.{w} Q α γ →
      ∀ t : ℝ≥0, 0 < t → ∀ (S : Set (ℝ → ℝ)) (L : ℝ),
      (∀ f ∈ S, Test f L) → UniformDecay S →
      (∀ n f, f ∈ S → ProductBound (value (Q n t) f)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ S, ∀ μ ν,
        0 ≤ delta (Q n t) f μ ν ∧ delta (Q n t) f μ ν ≤ value (Q n t) f μ *
          (C * (t:ℝ) ^ (-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,H⟩ := short_laplace.{w} ha hg
  refine ⟨C,hC,?_⟩
  intro Q hq t ht S L hs hd hp
  exact H t (by exact_mod_cast ht) (fun n => Q n t)
    (fun n => hq.probability n t) (hq.power t ht) (fun n => hq.mean n t ht) S L hs hd
    (fun n f hf => ⟨hq.decreases n t f L (hs f hf),hp n f hf⟩)

theorem compare_tail {P : Terminal} {b v : ℝ} {f : ℝ → ℝ}
    (hc : ExteriorComparison P f v) (hb : 0 ≤ b) (μ : State) (K : Set ℝ)
    (hk : MeasurableSet K) (ht : ∀ x ∉ K, smooth v f x ≤ b) :
    value P f (μ.restrict K) - value P f μ ≤ b * mass μ := by
  let ν := μ.restrict Kᶜ
  have he : μ.restrict K + ν = μ := by
    apply Subtype.ext
    exact Measure.restrict_add_restrict_compl hk
  have h := hc (μ.restrict K) ν
  rw [delta,he] at h
  refine h.trans ?_
  by_cases hint : Integrable (smooth v f) ν.toMeasure
  · have hle : smooth v f ≤ᵐ[ν.toMeasure] (fun _ => b) := by
      filter_upwards [ae_restrict_mem (μ := μ.toMeasure) hk.compl] with x hx using ht x hx
    refine (integral_mono_ae hint (integrable_const _) hle).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (mass_restrict_le μ Kᶜ) hb
  · rw [integral_undef hint]
    exact mul_nonneg hb (mass_nonneg _)

def ZeroError (P : Terminal) (f : ℝ → ℝ) (v a C ε : ℝ) : Prop :=
  ∀ ν : State, 1 - value P f ν ≤ C * v ^ (-a) * mass ν + ε

theorem short_zero (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ → ℝ≥0 → Terminal, L30Inputs.{w} Q α γ →
      ∀ t : ℝ≥0, 0 < t → ∀ (S : Set (ℝ → ℝ)) (L : ℝ),
      (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ S,
        ZeroError (Q n t) f t (powerIndex α γ + 1/2) C ε := by
  obtain ⟨C,hC,H⟩ := compact_laplace_loss.{w} ha hg
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro Q hq t ht S L hS hdec ε hε
  let v : ℝ := t
  have hv : 0 < v := by unfold v; exact_mod_cast ht
  let a := powerIndex α γ + 1/2
  let b := ε / 2 / v^a
  have hpos : 0 < v^a := by positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨R,hR⟩ := smooth_decay hv hS hdec b hb
  let K := Icc (-R) R
  filter_upwards [H v hv (fun n => Q n t) (fun n => hq.probability n t) (hq.power t ht)
    K isCompact_Icc L (ε/2) (half_pos hε)] with n hn f hf ν
  change 1 - value (Q n t) f ν ≤ max 1 C * v^(-a) * mass ν + ε
  by_cases hν : mass ν ≤ v^a
  · have hk : (ν.restrict K) Kᶜ = 0 := by
      rw [FiniteMeasure.restrict_apply _ _ measurableSet_Icc.compl]
      simp [K]
    have hi := hn (ν.restrict K) hk ((mass_restrict_le ν K).trans hν) f (hS f hf)
    have he := compare_tail (hq.comparison n t ht f L (hS f hf)) hb.le ν K measurableSet_Icc
      (fun x hx => hR f hf x (le_of_not_ge fun h => hx (abs_le.mp h)))
    have hcost : C * v^(-a) * mass (ν.restrict K) ≤ max 1 C * v^(-a) * mass ν :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (mass_restrict_le ν K) (mass_nonneg _) (by positivity)
    have htail : b * mass ν ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left hν hb.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
    change 1 - value (Q n t) f (ν.restrict K) ≤ C * v^(-a) * mass (ν.restrict K) + ε/2 at hi
    linarith
  · have hlarge : 1 ≤ v^(-a) * mass ν := by
      rw [Real.rpow_neg hv.le, inv_mul_eq_div]
      exact (one_le_div hpos).mpr (le_of_not_ge hν)
    rw [mul_assoc]
    have h1 := one_le_mul_of_one_le_of_one_le (le_max_left (1:ℝ) C) hlarge
    linarith [value_nn (Q n t) f ν]

end Unified.Hit27
