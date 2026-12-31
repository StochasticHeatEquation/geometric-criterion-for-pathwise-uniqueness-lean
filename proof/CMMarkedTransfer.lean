import CMMarkedSuccess
import CMStableLow
import CMReaderEstimates

/-! Normalized stable difference for the upward branch. It is identically
zero outside the true low event. A positive terminal mass therefore
forces a single upward edit in the prescribed bounded band. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

def terminalEstimates (s : ℝ≥0) (w M J : MarkedData → ℝ) (H : Set MarkedData)
    (c D q ε : ℝ) : Prop :=
  Integrable (M ∘ fullArray N .all) P ∧
  Integrable (fun ω => (M (fullArray N .all ω))^q) P ∧
  Integrable (J ∘ fullArray N .all) P ∧
  ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
    c ≤ P[M ∘ fullArray N .all | F s] ω ∧
    P[fun z => (M (fullArray N .all z))^q | F s] ω ≤ D ∧
    P[J ∘ fullArray N .all | F s] ω ≤ D ∧ P[ticket N H | F s] ω ≤ ε


set_option maxHeartbeats 2200000 in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem terminal_of_source {q : ℝ} {S : Kernel Ω Z} {X : Paths.Process Ω} {G : Filtration ℝ≥0 m}
    {s : ℝ≥0} (hG : G 0 = F s)
    {h : ℝ} (hh : 0 < h) (a x k C : ℝ)
    (Y : MarkedData → Strong.State) (w : MarkedData → ℝ) (Δ : MarkedData → Measure ℝ)
    {L D : ℝ≥0∞} {c ε : ℝ} (hq : 1 ≤ q) (hd : D ≠ ∞)
    (hx : Measurable (X 1)) (hstat : sourceDiagnostics P G S X L q)
    (hi : (∫⁻ ω, S ω univ ^ q ∂P) ≠ ∞)
    (ha : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
      c ≤ (condLExp (F s) P (fun z => S z univ) ω).toReal ∧
      condLExp (F s) P (fun z => S z univ ^ q) ω ≤ D)
    (hΔ : ∀ᵐ ω ∂P, Δ (fullArray N .all ω) = restore h a x (X 1 ω).toMeasure)
    (hpr : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
      P[ticket N (Y ⁻¹' profile h x k C)ᶜ | F s] ω ≤ ε) :
    terminalEstimates N s w (normMass h a Δ) (normFourth h a x Δ)
      (failed h x k C Y Δ) c (outputBound L D) q ε := by
  let U := normMass h a Δ ∘ fullArray N .all
  let V := normFourth h a x Δ ∘ fullArray N .all
  have ht := Real.rpow_pos_of_pos hh a
  have hu : ∀ᵐ ω ∂P, U ω = (X 1 ω).toMeasure.real univ := by
    filter_upwards [hΔ] with ω he
    change (Δ (fullArray N .all ω)).real univ / h^a = _
    rw [he,
      restore_mass hh,mul_div_cancel_left₀ _ ht.ne']
  have hv : ∀ᵐ ω ∂P, V ω = (raw4 0 (X 1 ω).toMeasure).toReal := by
    filter_upwards [hΔ] with ω he
    change (raw4 x (Δ (fullArray N .all ω))).toReal / (h^a*h^2) = _
    rw [he,restored_raw hh,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal (sq_nonneg h)]
    field_simp
  rw [← hG] at ha
  obtain ⟨hf,hr⟩ := read_source (A:={ω | 0 < w (fullArray N .all ω)}) hq hd hx hstat hi ha hu hv
  rw [hG] at hr
  obtain ⟨iu,iq,iv,hb⟩ := hr
  have he : ticket N (failed h x k C Y Δ) =ᵐ[P] ticket N (Y ⁻¹' profile h x k C)ᶜ := by
    filter_upwards [hf,hΔ] with ω he he'
    have hn : raw4 x (Δ (fullArray N .all ω)) ≠ ∞ := by
      rw [he',restored_raw hh]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he)
    have iff : ω ∈ fullArray N .all ⁻¹' failed h x k C Y Δ ↔
        ω ∈ fullArray N .all ⁻¹' (Y ⁻¹' profile h x k C)ᶜ :=
      ⟨fun e => e.elim (fun eq => (hn eq).elim) id, fun e => Or.inr e⟩
    unfold ticket
    by_cases hh' : ω ∈ fullArray N .all ⁻¹' failed h x k C Y Δ
    · rw [indicator_of_mem hh',indicator_of_mem (iff.mp hh')]
    · rw [indicator_of_notMem hh',indicator_of_notMem (mt iff.mpr hh')]
  refine ⟨iu,iq,iv,?_⟩
  filter_upwards [hb,hpr,condExp_congr_ae (m:=F s) he] with ω hw hp eq hw'
  obtain ⟨lo,up,hj⟩ := hw hw'
  exact ⟨lo,up,hj,eq.trans_le (hp hw')⟩


def oneWay (L : Set MarkedData) (T : MarkedData → MarkedData) (z : MarkedData) :=
  if z ∈ L then T z else z

def atState (r : Strong.Reader MarkedData) (μ : Strong.State) (t : ℝ≥0) (z : MarkedData) :=
  (r (μ,z)).val t

def restricted (w : MarkedData → ℝ) (X Y : MarkedData → Strong.State)
    (z : MarkedData) : Strong.State :=
  ⟨delta w X Y z,by
    classical
    unfold delta
    split
    · exact ⟨lt_of_le_of_lt (Measure.sub_le univ) (measure_lt_top _ _)⟩
    · infer_instance⟩

def relative (r : Strong.Reader MarkedData) (μ : Strong.State) (s h : ℝ≥0)
    (k x : ℝ) (w : MarkedData → ℝ) (L : Set MarkedData) (T : MarkedData → MarkedData) : Paths.Process Ω := fun v ω =>
  let t := s+h*v
  let X := atState r μ t
  Physical.focus h k x (restricted w X (X ∘ oneWay L T) (fullArray N .all ω))


omit [F.IsComplete P] [F.IsRightContinuous] in
theorem relative_restore (hh : 0 < h) (s : ℝ≥0) (k x : ℝ) (r : Strong.Reader MarkedData)
    (μ : Strong.State) (w : MarkedData → ℝ) (L : Set MarkedData) (T : MarkedData → MarkedData)
    (ω : Ω) :
    let X := atState r μ (s+h)
    delta w X (X ∘ oneWay L T) (fullArray N .all ω) =
      restore h (k+1/2) x (relative N r μ s h k x w L T 1 ω).toMeasure := by
  intro X
  simp only [relative,mul_one]
  exact (restore_focus hh k x
    (restricted w X (X ∘ oneWay L T) (fullArray N .all ω))).symm

theorem success_low {δ B A k x C : ℝ} (_hh : 0 < h) (hd : 0 < δ)
    {w : MarkedData → ℝ} {X : MarkedData → Strong.State} {L : Set MarkedData}
    {T : MarkedData → MarkedData} {z : MarkedData} :
    let Δ := delta w X (X ∘ oneWay L T)
    z ∈ good (normMass h (k+1/2) Δ) (normFourth h (k+1/2) x Δ)
      (failed h x k C X Δ) δ A B → z ∈ L := by
  intro Δ hz
  by_contra hn
  have e : normMass h (k+1/2) Δ z = 0 := by
    simp [normMass,Δ,delta,oneWay,hn]
  exact hd.not_ge (hz.1.trans_eq e)

end DotCM.Gate
#check @DotCM.Gate.terminal_of_source
#print axioms DotCM.Gate.terminal_of_source
#check @DotCM.Gate.relative_restore
#print axioms DotCM.Gate.relative_restore
#check @DotCM.Gate.success_low
#print axioms DotCM.Gate.success_low
