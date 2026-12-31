import Unified.DotTakeover.Halfline.HalflineKilledSeedOrder
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven
variable {H : Set ℝ} {d : ℝ} (p : Scheme) (μ : FiniteMeasure ℝ)
def gainProfile (u : Driven.Profile) : Plane → ℝ :=
  fun q => gain univ p.n p.ξ p.γ p.c p.C q.2 (u q.1 q.2)

theorem gainProfile_meas {u : Driven.Profile} (hm : Measurable (Function.uncurry u)) :
    Measurable (gainProfile p u) :=
  (measurable_const.mul hm).sub (measurable_const.mul
    ((measurable_cutoff MeasurableSet.univ p.n p.ξ p.γ).comp (measurable_snd.prodMk hm)))

theorem gainProfile_nonneg {u : Driven.Profile} (q : Plane) (hu : 0 ≤ u q.1 q.2) :
    0 ≤ gainProfile p u q :=
  gain_nonneg univ q.2 p.radius p.shift p.power.1 p.power.2 p.drift (gain_bound p) hu

theorem gainProfile_mono {u v : Driven.Profile} (q : Plane) (h : u q.1 q.2 ≤ v q.1 q.2) :
    gainProfile p u q ≤ gainProfile p v q :=
  sub_nonneg.mp (gain_increment univ q.2 p.radius p.shift p.power.1 p.power.2 p.drift
    (gain_bound p) h).1

def KilledSuper (M : Tape) (F : Driven.Profile) : Prop :=
  Measurable (Function.uncurry F) ∧ (∀ t x, 0 ≤ F t x) ∧
  (∀ q, Integrable (gainProfile p F) (kernel (weight H d p.C) q)) ∧
  (∀ q, markedSeed H d p μ M F q + ∫ z, gainProfile p F z ∂kernel (weight H d p.C) q ≤ F q.1 q.2)

theorem killed_iter_bounded (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂μ.toMeasure, y ∈ H) {M : Tape} (hs : Sparse M)
    {F : Driven.Profile} (hF : KilledSuper (H:=H) (d:=d) p μ M F)
    (n : ℕ) (q : Plane) :
    killedIter H d p μ n M q.1 q.2 ∈ Icc 0 (F q.1 q.2) := by
  induction n generalizing q with
  | zero => exact ⟨le_rfl,hF.2.1 _ _⟩
  | succ n ih =>
    let U := killedIter H d p μ n M
    have hm : Measurable (Function.uncurry U) :=
      (killed_iter_meas H d p μ (open_side side).measurableSet n).comp
        (measurable_const.prodMk measurable_id)
    have hi : Integrable (gainProfile p U) (kernel (weight H d p.C) q) :=
      (hF.2.2.1 q).mono' (gainProfile_meas p hm).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (gainProfile_nonneg p z (ih z).1)]
          exact gainProfile_mono p z (ih z).2)
    change markedSeed H d p μ M U q + ∫ z, gainProfile p U z ∂kernel (weight H d p.C) q
      ∈ Icc 0 (F q.1 q.2)
    refine ⟨add_nonneg (marked_seed_nonneg p μ side hb M U q)
      (integral_nonneg fun z => gainProfile_nonneg p z (ih z).1),?_⟩
    exact (add_le_add (marked_seed_mono p μ side hs q (fun r _ x => (ih (r,x)).2))
      (integral_mono hi (hF.2.2.1 q) (fun z => gainProfile_mono p z (ih z).2))).trans (hF.2.2.2 q)

theorem killed_iter_gain_integrable (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂μ.toMeasure, y ∈ H) {M : Tape} (hs : Sparse M)
    {F : Driven.Profile} (hF : KilledSuper (H:=H) (d:=d) p μ M F)
    (n : ℕ) (q : Plane) :
    Integrable (gainProfile p (killedIter H d p μ n M)) (kernel (weight H d p.C) q) := by
  have hm : Measurable (Function.uncurry (killedIter H d p μ n M)) :=
      (killed_iter_meas H d p μ (open_side side).measurableSet n).comp
        (measurable_const.prodMk measurable_id)
  refine (hF.2.2.1 q).mono' (gainProfile_meas p hm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h := killed_iter_bounded p μ side hb hs hF n z
  rw [Real.norm_of_nonneg (gainProfile_nonneg p z h.1)]
  exact gainProfile_mono p z h.2

theorem killed_iter_increasing (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂μ.toMeasure, y ∈ H) {M : Tape} (hs : Sparse M)
    {F : Driven.Profile} (hF : KilledSuper (H:=H) (d:=d) p μ M F)
    (q : Plane) : Monotone (fun n => killedIter H d p μ n M q.1 q.2) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing q with
  | zero => exact (killed_iter_bounded p μ side hb hs hF 1 q).1
  | succ n ih =>
    change markedSeed H d p μ M (killedIter H d p μ n M) q +
      ∫ z, gainProfile p (killedIter H d p μ n M) z ∂kernel (weight H d p.C) q ≤
      markedSeed H d p μ M (killedIter H d p μ (n+1) M) q +
      ∫ z, gainProfile p (killedIter H d p μ (n+1) M) z ∂kernel (weight H d p.C) q
    exact add_le_add (marked_seed_mono p μ side hs q (fun r _ x => ih (r,x)))
      (integral_mono (killed_iter_gain_integrable p μ side hb hs hF n q)
        (killed_iter_gain_integrable p μ side hb hs hF (n+1) q)
        (fun z => gainProfile_mono p z (ih z)))

theorem killed_field_limit (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂μ.toMeasure, y ∈ H) {M : Tape} (hs : Sparse M)
    {F : Driven.Profile} (hF : KilledSuper (H:=H) (d:=d) p μ M F)
    (q : Plane) :
    Tendsto (fun n => killedIter H d p μ n M q.1 q.2) atTop (𝓝 (killedField H d p μ M q.1 q.2)) :=
  tendsto_atTop_ciSup (killed_iter_increasing p μ side hb hs hF q)
    ⟨F q.1 q.2,forall_mem_range.mpr fun n => (killed_iter_bounded p μ side hb hs hF n q).2⟩

theorem killed_field_bounded (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂μ.toMeasure, y ∈ H) {M : Tape} (hs : Sparse M)
    {F : Driven.Profile} (hF : KilledSuper (H:=H) (d:=d) p μ M F)
    (q : Plane) :
    killedField H d p μ M q.1 q.2 ∈ Icc 0 (F q.1 q.2) :=
  isClosed_Icc.mem_of_tendsto (killed_field_limit p μ side hb hs hF q)
    (Eventually.of_forall fun n => killed_iter_bounded p μ side hb hs hF n q)

#print axioms killed_iter_bounded
#print axioms killed_iter_increasing
#print axioms killed_field_limit
#print axioms killed_field_bounded
end SHEClosed.Actual.Takeover.Halfline
