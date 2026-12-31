import Safe13
import Transfer13
import Density13
import Unified.DotTakeover.StoppedShapeUnified
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Unified.DotTakeover.StoppedShapeUnified
variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    (S : PowerData μ F γ ν X u)

theorem actual_version (ha : 0 < a) (T : ℝ≥0) :
    ∃ D : PathData Ω, IsSFiniteKernel D.m ∧ D.T = T ∧
      ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a (alpha S*γ) T o := by
  cases S with
  | gaussian W g => exact gaussian_version g ha T
  | stable b N s => exact stable_version s.toLocal ha T

include S in
theorem no_revive :
    ∀ᵐ o ∂μ, ∀ t : ℝ, 0 < t → LeftMeasure X o t = 0 →
      (X t.toNNReal o : Measure ℝ) = 0 := by
  cases S with
  | stable b N s => exact stable_no_revive s.toLocal
  | gaussian W g =>
    filter_upwards [g.paths.gaussian rfl] with o ho
    intro t _ ht
    exact (gaussian_order ho t).symm.trans ht

theorem mass_integral {o : Ω} (r : Realized D X u a j T o) (m : Matches D X o)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    D.mass o s = (D.m (s,o)).real univ := by
  rw [mass_real r hs,m,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

theorem pre_bounds (P : Gen.Par) (ha : 0 < a) {b : ℝ} (hab : a ≤ b) (R : ℝ)
    (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o)
    (i : ℕ) : ∃ δ U : ℝ, 0 < δ ∧
      ∀ᵐ z ∂ST μ D.T, z.1 < stop D i z.2 →
        (D.m z).real univ ≤ i+1 ∧
        ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R →
         ((win P D ha).now (z,x,h)).z ∈ Icc δ U := by
  obtain ⟨L,H,hL,hH,hc⟩ := P.heat_window ha hab R
  refine ⟨L/((i:ℝ)+1),H*((i:ℝ)+1),by positivity,?_⟩
  have ht : ∀ᵐ z ∂ST μ D.T, z.1 ∈ Ioc 0 D.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht,Measure.quasiMeasurePreserving_snd.ae ver] with z hz ho
  intro act
  have h : z.1 ∈ Icc 0 D.T := ⟨hz.1.le,hz.2⟩
  obtain ⟨lo,up⟩ := pre_clock D.hT (D.Z z.2) (D.mass z.2) (D.Aj z.2) (D.A₂ z.2) i h.1 act
  have hm := (max_le_iff.mp up).1
  rw [mass_integral ho.2 ho.1 h] at hm
  refine ⟨hm,?_⟩
  intro r hr x hx
  have hf : IsFiniteMeasure (D.m z) := by rw [ho.1 z.1];infer_instance
  have he : D.Z z.2 z.1 = ∫ y, witnessHeat a y ∂D.m z := by
    rw [ho.1 z.1,z_real ho.2 ha h,anchor_eq ha]
  rw [he] at lo
  have hmass : (∫ _y : ℝ, (1:ℝ) ∂D.m z) ≤ (i:ℝ)+1 := by simpa using hm
  change (P.stateAt (D.m z) (posH a r) x (posH_pos ha r)).z ∈ _
  simp only [stateAt,posH,ite_eq_left (ha.trans_le hr.1)]
  exact P.state_bounds (ha.trans_le hr.1) hL hH i _ (hc r hr x hx) lo hmass
