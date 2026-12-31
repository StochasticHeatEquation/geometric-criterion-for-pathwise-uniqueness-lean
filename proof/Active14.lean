import Interval14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable {b δ L : ℝ} (hl : 0 ≤ L)
local notation "Π₁" => Panel P a b δ L
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

variable [IsProbabilityMeasure μ] {R : ℝ}
local notation "dV" => boxVol μ D.T R a b

omit hl in
theorem active_est (hab : a ≤ b) (σ : ℝ)
    (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o)
    (good : ∀ᵐ z ∂ST μ D.T, Good D ρ z) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ p ∂dV, p ∈ (win P D ha).active i →
      |-atH a p * hPsi P D ha A ρ p + σ * valPsi P D ha A p| ≤ B ∧
      |-atH a p / 2 * xxH P D ha A ρ p| ≤ B := by
  obtain ⟨δ,U,hδ,hbd⟩ := pre_bounds P ha hab R ver i
  have hi : 0 ≤ (i:ℝ)+1 := by positivity
  obtain ⟨⟨M,hM,hh⟩,⟨N,hN,hx⟩⟩ := derivative_est P ha A (b:=b) hi hδ
  obtain ⟨C,hC,hc⟩ := P.bounded A
  have hb := ha.trans_le hab
  refine ⟨b*M+|σ| * C+b/2*N,by positivity,?_⟩
  have hs : ∀ᵐ p ∂dV, p.2.1 ∈ Ioc (-R) R :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc))
  have ht : ∀ᵐ p ∂dV, p.2.2 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioc))
  filter_upwards [hs,ht,pull_good D (a:=a) μ R b hbd,pull_good D (a:=a) μ R b good]
    with p hp hr hm hg
  intro act
  have ht' : p.2.2 ∈ Icc a b := ⟨hr.1.le,hr.2⟩
  have hz := ((hm act).2 _ ht' p.2.1 (abs_le.mpr ⟨hp.1.le,hp.2⟩)).1
  have hpz := hδ.trans_le hz
  rw [obs_q P ha hg,posH_eq b ha ht'] at hz
  have hmass := (hm act).1
  rw [hg.1] at hmass
  let v : Panel P a b δ ((i:ℝ)+1) := ⟨ρ p.1,p.2.1,p.2.2,ht',hg.2,hmass,hz⟩
  have he : atH a p = p.2.2 := posH_eq b ha ht'
  have hu : 0 < p.2.2 := ha.trans hr.1
  have hv : |valPsi P D ha A p| ≤ C :=
    (hc _ hpz.le _ ((win P D ha).now p).prob).1
  rw [hPsi,xxH,if_neg hpz.ne',if_neg hpz.ne',he]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg,abs_of_pos hu,abs_mul]
    exact (add_le_add (mul_le_mul hr.2 (hh v) (abs_nonneg _) hb.le)
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))).trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_mul,abs_div,abs_neg,abs_of_pos hu,abs_of_pos (show 0 < (2:ℝ) by norm_num)]
    exact (mul_le_mul (div_le_div_of_nonneg_right hr.2 (by norm_num)) (hx v)
      (abs_nonneg _) (by positivity)).trans (le_add_of_nonneg_left (by positivity))
