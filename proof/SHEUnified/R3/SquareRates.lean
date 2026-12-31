import SHEUnified.R3.AcceptedMarks

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {κ : Measure ℝ} {ε : ℝ}

def fullSecond (κ : Measure ℝ) : ℝ := ∫ z in Ioi (0 : ℝ), z ^ 2 ∂κ
def cutFirst (L : Model D) : ℝ := ∫ z in Ici L.ε, z ∂L.κ
def cutSecond (L : Model D) : ℝ := ∫ z in Ici L.ε, z ^ 2 ∂L.κ
def squareCost (L : Model D) : ℝ := fullSecond L.κ / L.l
def discount (L : Model D) (r : ℝ) : ℝ := Real.exp (-squareCost L * r)

theorem cut_moments (h : Integrable (fun z : ℝ => z ^ 2) (κ.restrict (Ioi 0)))
    (hε : 0 < ε) :
    Integrable (fun z : ℝ => z) (κ.restrict (Ici ε)) ∧
    Integrable (fun z : ℝ => z ^ 2) (κ.restrict (Ici ε)) ∧
    (∫ z in Ici ε, z ^ 2 ∂κ) ≤ fullSecond κ := by
  have hm : κ.restrict (Ici ε) ≤ κ.restrict (Ioi 0) :=
    Measure.restrict_mono (fun _ hz => hε.trans_le hz) le_rfl
  have hs := h.mono_measure hm
  refine ⟨?_,hs,integral_mono_measure hm (ae_of_all _ fun z => sq_nonneg z) h⟩
  refine (hs.div_const ε).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  have ha := hε.le.trans hz
  rw [Real.norm_of_nonneg ha,le_div_iff₀ hε,sq]
  exact mul_le_mul_of_nonneg_left hz ha

theorem second_nonneg (κ : Measure ℝ) : 0 ≤ fullSecond κ :=
  integral_nonneg fun _ => sq_nonneg _

theorem cost_nonneg (L : Model D) : 0 ≤ squareCost L :=
  div_nonneg (second_nonneg _) L.hl.le

theorem discount_mem (L : Model D) (r : ℝ≥0) :
    0 < discount L r ∧ discount L r ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cost_nonneg _)) r.coe_nonneg)⟩

theorem cutFirst_nonneg (L : Model D) : 0 ≤ cutFirst L := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  exact L.hε.le.trans hz

theorem cutSecond_nonneg (L : Model D) : 0 ≤ cutSecond L :=
  integral_nonneg fun _ => sq_nonneg _

def siteRate (L : Model D) (x : ℤ → ℝ) (i : ℤ) := L.l * L.e i * x i ^ L.α
def totalRate (L : Model D) (x : ℤ → ℝ) := ∑ i ∈ D, siteRate L x i
def squareCharge (L : Model D) (x : ℤ → ℝ) :=
  (2 * mass L x * cutFirst L + cutSecond L) * totalRate L x

theorem rate_square_bound (L : Model D) (hα : L.α = 2)
    {x : ℤ → ℝ} (hx : ∀ i ∈ D, 0 ≤ x i) :
    0 ≤ totalRate L x ∧ totalRate L x ≤ mass L x ^ 2 / L.l := by
  have hl := L.hl
  let a := ∑ i ∈ D, x i
  have h (i : ℤ) (hi : i ∈ D) :
      0 ≤ siteRate L x i ∧ siteRate L x i ≤ L.l * (x i * a) := by
    have hp := hx i hi
    have hu : x i ≤ a := Finset.single_le_sum hx hi
    have ha := hp.trans hu
    rw [siteRate,hα,Real.rpow_two]
    rcases L.binary i hi with he | he
    · rw [he,mul_zero,zero_mul]
      exact ⟨le_rfl,mul_nonneg hl.le (mul_nonneg hp ha)⟩
    · rw [he,mul_one,sq]
      exact ⟨mul_nonneg hl.le (mul_self_nonneg _),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hp) hl.le⟩
  refine ⟨Finset.sum_nonneg fun i hi => (h i hi).1,?_⟩
  calc
    totalRate L x ≤ ∑ i ∈ D, L.l * (x i * a) := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = mass L x ^ 2 / L.l := by
      rw [← Finset.mul_sum,← Finset.sum_mul,mass,eq_div_iff hl.ne']
      unfold a
      ring

theorem mass_drift_le (L : Model D) {x : ℤ → ℝ} (hx : ∀ i ∈ D, 0 ≤ x i) :
    L.l * (∑ i ∈ D, rawDrift L x i) ≤ -(cutFirst L * totalRate L x) := by
  have he (i : ℤ) : rawDrift L x i = Unified.Theory13.heat D L.l x i -
      cutFirst L * L.e i * x i ^ L.α := rfl
  simp_rw [he]
  rw [Finset.sum_sub_distrib,mul_sub]
  have eq : L.l * (∑ i ∈ D, cutFirst L * L.e i * x i ^ L.α) =
      cutFirst L * totalRate L x := by
    rw [totalRate,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold siteRate
    ring
  rw [eq]
  have hh := mul_nonpos_of_nonneg_of_nonpos L.hl.le (Unified.Theory13.heat_nonpos D L.l hx)
  linarith only [hh]

/-- The linear term cancels the reaction exactly. Only the heat boundary
and the quadratic mark cost are estimated. -/
theorem square_generator_le (L : Model D) (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    {x : ℤ → ℝ} (hx : ∀ i ∈ D, 0 ≤ x i) :
    2 * mass L x * (L.l * ∑ i ∈ D, rawDrift L x i) -
      squareCost L * mass L x ^ 2 ≤ -squareCharge L x := by
  have hp : 0 ≤ mass L x := mul_nonneg L.hl.le (Finset.sum_nonneg hx)
  obtain ⟨hq,hr⟩ := rate_square_bound L hα hx
  have hb : cutSecond L ≤ fullSecond L.κ := (cut_moments hκ L.hε).2.2
  have hh : cutSecond L * totalRate L x ≤ squareCost L * mass L x ^ 2 := by
    refine (mul_le_mul hb hr hq (second_nonneg _)).trans_eq ?_
    rw [squareCost]
    ring
  have hm := mul_le_mul_of_nonneg_left (mass_drift_le L hx) (show 0 ≤ 2 * mass L x by positivity)
  unfold squareCharge
  linarith only [hm,hh]

end SHEUnified.R3
