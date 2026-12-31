import Unified.Theory14.EventCounts
import Unified.Theory14.ArrivalBridge

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {D : Finset ℤ} {T : ℝ≥0} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {q : ℝ≥0 × Ω → ℝ} {b : ℝ}

/-- Theory13.Points.box. The horizon and the closed lower cutoff on z
are already part of the site intensity. -/
def box (b : ℝ) : Set Point := {p | 0 < p.2.2 ∧ p.2.2 ≤ b}

theorem box_meas (b : ℝ) : MeasurableSet (box b) := measurable_snd.snd measurableSet_Ioc

theorem box_fin (L : Model D) (T : ℝ≥0) (b : ℝ) : siteIntensity L T (box b) ≠ ∞ := by
  have he : box b = univ ×ˢ univ ×ˢ Ioc 0 b := by ext p; simp [box]
  rw [he,siteIntensity,Measure.prod_prod,tail,Measure.prod_prod]
  apply ENNReal.mul_ne_top (measure_ne_top _ _)
  apply ENNReal.mul_ne_top (measure_ne_top _ _)
  exact ne_top_of_le_ne_top (measure_Ioc_lt_top.ne) (Measure.restrict_apply_le _ _)

theorem site_records (H : SitePRM P L T N) (i : ↥D) (b : ℝ) :
    ∀ᵐ ω ∂P, Records (N i.val ω) (box b) (read (N i.val ω) (box b)) := by
  filter_upwards [H.version i (box_meas b) (box_fin L T b),
    H.atomic_window i (box_meas b) (box_fin L T b),H.no_multiple,H.time_simple]
    with ω hc ha hu ht
  refine records_of_window (box_meas b) hc ha (hu i) ?_
  intro p hp r hr he
  have h : (i,p) = (i,r) := ht (show (i,p) ∈ points D N ω from hp)
    (show (i,r) ∈ points D N ω from hr) (congrArg NNReal.toReal he)
  exact congrArg Prod.snd h

def accept (q : ℝ≥0 × Ω → ℝ) (ω : Ω) : Set Point :=
  {p | 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω)}

theorem accept_meas (hq : Measurable[F.predictable] q) :
    MeasurableSet {z : Ω × Point | z.2 ∈ accept q z.1} := by
  have h := (hq.mono (SheTheorem.predictable_le_ambient F) le_rfl).comp
    (measurable_snd.fst.prodMk measurable_fst :
      Measurable (fun z : Ω × Point => (z.2.1,z.1)))
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd.snd.snd).inter
    (measurableSet_le measurable_snd.snd.snd h)

theorem accept_section (hq : Measurable[F.predictable] q) (ω : Ω) :
    MeasurableSet (accept q ω) := measurable_prodMk_left (accept_meas hq)

def acceptedList (N : Ω → Measure Raw) (b : ℝ) (q : ℝ≥0 × Ω → ℝ) (ω : Ω) :=
  select (accept q ω) (read (N ω) (box b))

omit [IsProbabilityMeasure P] in
theorem accepted_meas (H : SitePRM P L T N) (i : ↥D) (b : ℝ)
    (hq : Measurable[F.predictable] q) : Measurable (acceptedList (N i.val) b q) :=
  select_meas (read_meas (fun _ hs => (Measure.measurable_coe hs).comp (H.measurable i))
    (box_meas b)) (accept_meas hq)

theorem accepted_records (H : SitePRM P L T N) (i : ↥D) (hb : ∀ x, q x ≤ b) :
    ∀ᵐ ω ∂P, Records (N i.val ω) (accept q ω) (acceptedList (N i.val) b q ω) := by
  filter_upwards [site_records H i b] with ω h
  have he : accept q ω ⊆ box b := fun p hp => ⟨hp.1,hp.2.trans (hb _)⟩
  have hs := h.select (accept q ω)
  rw [inter_eq_self_of_subset_right he] at hs
  exact hs

/-- The original nonnegative raw jump integral of Theory13.Compensation. -/
def rawJump (N : Ω → Measure Raw) (q : ℝ≥0 × Ω → ℝ) (ω : Ω) :=
  ∫⁻ p, if 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω) then ENNReal.ofReal p.2.1 else 0 ∂N ω

theorem rawJump_eq {M : Ω → Measure Raw} {l : List Point} {ω : Ω}
    (hq : Measurable[F.predictable] q) (h : Records (M ω) (accept q ω) l) :
    rawJump M q ω = (l.map (fun p => ENNReal.ofReal p.2.1)).sum := by
  classical
  have he : (fun p : Point => if 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω)
      then ENNReal.ofReal p.2.1 else 0) =
      (accept q ω).indicator (fun p => ENNReal.ofReal p.2.1) := by
    funext p
    by_cases hp : 0 < p.2.2 ∧ p.2.2 ≤ q (p.1,ω) <;> simp [indicator,accept,hp]
  rw [rawJump,he,lintegral_indicator (accept_section hq ω)]
  exact h.lintegral _

theorem jump_eq (H : SitePRM P L T N) (i : ↥D) (hq : Measurable[F.predictable] q)
    (hb : ∀ x, q x ≤ b) : ∀ᵐ ω ∂P,
    (rawJump (N i.val) q ω).toReal =
      ((acceptedList (N i.val) b q ω).map (fun p => p.2.1)).sum := by
  filter_upwards [accepted_records H i hb,H.legal_ae] with ω h hg
  rw [rawJump_eq hq h,← List.sum_toFinset _ h.ordered.nodup,
    ← List.sum_toFinset _ h.ordered.nodup,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro p hp
  have hat := ((h.mem p).mp (List.mem_toFinset.mp hp)).2
  exact ENNReal.toReal_ofReal (L.hε.le.trans (hg (i,p) hat).2)

end Unified.Theory14.Events
