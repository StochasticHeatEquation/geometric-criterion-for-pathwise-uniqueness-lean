import CMSourceSample
import CMStablePast

/-! The time of the one-sided physical edit. A high first mark means
no edit, including when lower marks occur strictly later. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Order43
open Classical DotCM.Gate DotCM.Cells Group17.StableArray SHEClosed.Actual.Tight
open Unified.Local17.Zoom.Jump (markUnit)
set_option maxHeartbeats 1900000
variable {a : Index} {c : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (D : MarkedPRM a P F) {h : ℝ≥0}

def lowTime (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ω : Ω) : WithTop ℝ≥0 :=
  if D.N ω ∈ beforeLow a s hh x hc then
    ((sample D s hh x hc (fun v => (v.2.1 : ℝ)) 0 ω).toNNReal : WithTop ℝ≥0)
  else ⊤

theorem lowTime_hit (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ω : Ω) {p : Point}
    (hp : first (actualBand a s hh x hc) p (D.N ω)) (hl : rank a c (p.2.2 / markUnit a h) < 1/2) :
    lowTime D s hh x hc ω = (p.1 : WithTop ℝ≥0) := by
  rw [lowTime,if_pos ((low_iff s hh x hc hp).mpr hl),sample_eq D s hh x hc _ _ ω hp hl,
    Real.toNNReal_coe]

theorem reached (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (t : ℝ≥0) (ω : Ω) :
    lowTime D s hh x hc ω ≤ (t : WithTop ℝ≥0) ↔
    ∃ p, first (actualBand a s hh x hc) p (D.N ω) ∧
      rank a c (p.2.2 / markUnit a h) < 1/2 ∧ p.1 ≤ t := by
  constructor
  · intro ht
    by_cases he : D.N ω ∈ beforeLow a s hh x hc
    · obtain ⟨p,hp,hl⟩ := he
      rw [lowTime_hit D s hh x hc ω hp hl,WithTop.coe_le_coe] at ht
      exact ⟨p,hp,hl,ht⟩
    rw [lowTime,if_neg he] at ht
    exact ((WithTop.coe_lt_top t).not_ge ht).elim
  rintro ⟨p,hp,hl,ht⟩
  rw [lowTime_hit D s hh x hc ω hp hl,WithTop.coe_le_coe]
  exact ht

theorem counts_past [F.IsComplete P] (t : ℝ≥0) :
    Measurable[F t] (fun ω => oldMarks t (D.N ω)) :=
  (counts_seen D t).mono ((Couple.jumpPast_le D t).trans inf_le_left) le_rfl

theorem low_stop [F.IsComplete P] (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    IsStoppingTime F (lowTime D s hh x hc) := by
  intro t
  have hm := counts_past D t (beforeLow_meas a s hh x hc)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) hm
  filter_upwards [Theory11.Insertion.window_finite D (actualBand a s hh x hc)] with ω hf
  change lowTime D s hh x hc ω ≤ (t : WithTop ℝ≥0) ↔ oldMarks t (D.N ω) ∈ beforeLow a s hh x hc
  rw [reached]
  constructor
  · rintro ⟨p,hp,hl,ht⟩
    exact ⟨p,(first_seen (actualBand a s hh x hc) hf t).mpr ⟨hp,ht⟩,hl⟩
  rintro ⟨p,hp,hl⟩
  obtain ⟨hp',ht⟩ := (first_seen (actualBand a s hh x hc) hf t).mp hp
  exact ⟨p,hp',hl,ht⟩

/-- A prefix read with no choice of a point on the underlying space. -/
def prefixValue (B : Window a) (R : Ω → Measure Point) (f : Ω × Point → ℝ) (ω : Ω) :=
  ∫ p, f (ω,p) ∂chosen B (R ω)

theorem prefix_meas (B : Window a) {R : Ω → Measure Point} (mr : Measurable R)
    {f : Ω × Point → ℝ} (mf : Measurable f) : Measurable (prefixValue B R f) := by
  let κ : Kernel Ω Point := ⟨fun ω => chosen B (R ω),(chosen_meas B).comp mr⟩
  letI : IsFiniteKernel κ := by
    refine ⟨1,by finiteness,fun ω => ?_⟩
    change chosen B (R ω) univ ≤ 1
    by_cases he : ∃ p, first B p (R ω)
    · obtain ⟨p,hp⟩ := he
      simp [chosen_single B hp]
    simp [chosen_none B he]
  exact (mf.stronglyMeasurable.integral_kernel_prod_right' (κ:=κ)).measurable

/-- For each deterministic prefix the read needs only a measurable
representative on points in that prefix. The value on the other
configurations is the fixed default. -/
theorem sample_known [F.IsComplete P] (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (f : Ω × Point → ℝ) (d : ℝ)
    (past : ∀ t : ℝ≥0, ∃ g : Ω × Point → ℝ, Measurable[(F t).prod inferInstance] g ∧
      ∀ ω p, p ∈ (actualBand a s hh x hc).carrier → p.1 ≤ t → f (ω,p) = g (ω,p)) :
    Measurable[(low_stop D s hh x hc).measurableSpace] (sample D s hh x hc f d) := by
  let τ := lowTime D s hh x hc
  let b := actualBand a s hh x hc
  let Y := sample D s hh x hc f d
  let Z (t : ℝ≥0) (ω : Ω) := if τ ω ≤ (t : WithTop ℝ≥0) then Y ω else d
  have hm (t : ℝ≥0) : Measurable[F t] (Z t) := by
    obtain ⟨g,mg,eg⟩ := past t
    let R := fun ω => oldMarks t (D.N ω)
    have mR : Measurable[F t] R := counts_past D t
    have mk : Measurable[F t] (prefixValue b R g) :=
      prefix_meas (m:=F t) b mR mg
    have e : Z t = fun ω => if τ ω ≤ (t : WithTop ℝ≥0) then prefixValue b R g ω else d := by
      funext ω
      by_cases ht : τ ω ≤ (t : WithTop ℝ≥0)
      · obtain ⟨p,hp,hl,hle⟩ := (reached D s hh x hc t ω).mp ht
        have hp' : first b p (R ω) := (first_seen b hp.1 t).mpr ⟨hp,hle⟩
        simp only [Z,if_pos ht,Y,sample_eq D s hh x hc f d ω hp hl,prefixValue,
          chosen_single b hp',integral_dirac,eg ω p hp.2.1 hle]
      simp only [Z,if_neg ht]
    rw [e]
    exact Measurable.ite (low_stop D s hh x hc t) mk measurable_const
  have hy : Y = Z (s+h/2) := by
    funext ω
    by_cases he : D.N ω ∈ beforeLow a s hh x hc
    · obtain ⟨p,hp,hl⟩ := he
      have ht : τ ω ≤ ((s+h/2:ℝ≥0) : WithTop ℝ≥0) :=
        (reached D s hh x hc _ ω).mpr ⟨p,hp,hl,hp.2.1.1.2⟩
      simp only [Z,if_pos ht]
    simp [Y,Z,τ,lowTime,sample,he]
  intro E hE
  refine ((low_stop D s hh x hc).measurableSet _).mpr ⟨?_,fun t => ?_⟩
  · change MeasurableSet[⨆ t, F t] (Y ⁻¹' E)
    rw [hy]
    exact le_iSup (fun t => F t) (s+h/2) _ (hm _ hE)
  have e : Y ⁻¹' E ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      Z t ⁻¹' E ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    exact and_congr_left fun h => by
      change τ ω ≤ (t : WithTop ℝ≥0) at h
      simp only [mem_preimage,Z,if_pos h]
  change MeasurableSet[F t] (Y ⁻¹' E ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)})
  rw [e]
  exact (hm t hE).inter (low_stop D s hh x hc t)

end DotCM.Order43
