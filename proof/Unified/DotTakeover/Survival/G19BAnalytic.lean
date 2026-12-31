import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.Group19

open scoped Pointwise

def collar (A : Set ℝ) (b : ℝ) := A + Ioo (-b) b

theorem collar_outside {A : Set ℝ} {b y : ℝ} (ord : A.OrdConnected) (hb : 0 < b)
    (hy : y ∉ collar A b) :
    (∀ z ∈ A, y ≤ z - b) ∨ (∀ z ∈ A, z + b ≤ y) := by
  have sep (z : ℝ) (hz : z ∈ A) : y ≤ z-b ∨ z+b ≤ y := by
    by_contra! bad
    exact hy ⟨z,hz,y-z,⟨by linarith,by linarith⟩,by ring⟩
  by_cases left : ∀ z ∈ A, y ≤ z-b
  · exact Or.inl left
  right
  push Not at left
  obtain ⟨x,hx,e⟩ := left
  have lo := (sep x hx).resolve_left (not_le.mpr e)
  intro z hz
  rcases sep z hz with hi | hi
  · have hm : y ∈ A := ord.out hx hz ⟨by linarith, by linarith⟩
    rcases sep y hm with h | h <;> linarith
  exact hi

theorem collar_move {A : Set ℝ} {c b s : ℝ} (hs : c + |s| ≤ b) :
    ∀ x ∈ collar A c, s+x ∈ collar A b := by
  rintro _ ⟨z,hz,u,⟨hu,hu'⟩,rfl⟩
  obtain ⟨hl,hr⟩ := abs_le.mp (show |s| ≤ b-c by linarith)
  exact ⟨z,hz,s+u,⟨by linarith,by linarith⟩,by ring⟩

theorem collar_volume {A : Set ℝ} {a b w : ℝ} (ha : A ⊆ Icc a (a+w))
    (hw : 0 ≤ w) (hb : 0 ≤ b) :
    volume (collar A b) ≠ ∞ ∧ volume.real (collar A b) ≤ w + 2*b := by
  have sub : collar A b ⊆ Ioo (a-b) (a+w+b) := by
    rintro _ ⟨z,hz,u,⟨hu,hu'⟩,rfl⟩
    obtain ⟨hl,hr⟩ := ha hz
    constructor <;> linarith
  refine ⟨measure_ne_top_of_subset sub measure_Ioo_lt_top.ne,
    (measureReal_mono sub measure_Ioo_lt_top.ne).trans ?_⟩
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  linarith

theorem collar_direction {A : Set ℝ} {b c s y : ℝ} (ord : A.OrdConnected)
    (hc : 0 < c) (hs : 0 < s) (h : c+s ≤ b) (hy : y ∉ collar A b) :
    ∃ d : ℝ, |d| = s ∧ ∀ x ∈ collar A c, d^2 ≤ d*(y-x) := by
  rcases collar_outside ord (show 0 < b by linarith) hy with left | right
  · refine ⟨-s,by rw [abs_neg,abs_of_pos hs],?_⟩
    rintro _ ⟨z,hz,u,⟨hu,_⟩,rfl⟩
    have sep : s ≤ z+u-y := by linarith [left z hz]
    linarith only [mul_le_mul_of_nonneg_left sep hs.le]
  refine ⟨s,abs_of_pos hs,?_⟩
  rintro _ ⟨z,hz,u,⟨_,hu⟩,rfl⟩
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by linarith [right z hz]) hs.le

theorem half_sqrt_le {r : ℝ} (hr : 0 < r) :
    Real.sqrt (r/2) ≤ 3/4 * Real.sqrt r := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg (r/2)) (by positivity : 0 ≤ 3/4 * Real.sqrt r)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hr.le]
  linarith

theorem gap_power_bound {x z j : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hj : 1 ≤ j) :
    z^j ≤ (x+z)^j-x^j :=
  le_sub_iff_add_le'.mpr (Real.add_rpow_le_rpow_add hx hz hj)

theorem clock_scale_identity {t a j α L c l : ℝ} (ht : 0 < t) (hL : 0 < L)
    (hc : 0 < c) (hl : 0 < l) (ha : a*(α-j) = (3-j)/2) :
    ((t^a)⁻¹)^j * (L*Real.sqrt t)^(j-1) / (l*(t^a)⁻¹*c)^α =
      t * (L^(j-1)/c^α) / l^α := by
  have h : ((t^a)⁻¹)^j * (Real.sqrt t)^(j-1) = t * ((t^a)⁻¹)^α := by
    rw [← Real.rpow_neg ht.le,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le,← Real.rpow_mul ht.le,← Real.rpow_add ht]
    conv_rhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    congr 1
    linarith
  rw [Real.mul_rpow hL.le (Real.sqrt_nonneg _),
    Real.mul_rpow (by positivity : 0 ≤ l * (t^a)⁻¹) hc.le,
    Real.mul_rpow hl.le (by positivity : 0 ≤ (t^a)⁻¹),
    mul_left_comm _ (L^(j-1)),h]
  have he : 0 < ((t^a)⁻¹)^α := by positivity
  field_simp

theorem affine_slab {t : ℝ} (ht : 0 < t) (b h : ℝ) :
    MeasurePreserving (fun v : ℝ => b+t*v) (volume.restrict (Ioc 0 h))
      (ENNReal.ofReal t⁻¹ • volume.restrict (Ioc b (b+t*h))) := by
  have m : MeasurePreserving (fun v : ℝ => t*v) volume (ENNReal.ofReal t⁻¹ • volume) :=
    ⟨measurable_const_mul t, by rw [Real.map_volume_mul_left ht.ne',abs_of_pos (inv_pos.mpr ht)]⟩
  have f : MeasurePreserving (fun v : ℝ => b+t*v) volume (ENNReal.ofReal t⁻¹ • volume) :=
    ((measurePreserving_add_left volume b).smul_measure (ENNReal.ofReal t⁻¹)).comp m
  have e : (fun v : ℝ => b+t*v) ⁻¹' Ioc b (b+t*h) = Ioc 0 h := by
    ext x
    change (b < b+t*x ∧ b+t*x ≤ b+t*h) ↔ 0 < x ∧ x ≤ h
    rw [lt_add_iff_pos_right,add_le_add_iff_left,mul_le_mul_iff_right₀ ht,
      mul_pos_iff_of_pos_left ht]
  rw [← Measure.restrict_smul,← e]
  exact f.restrict_preimage measurableSet_Ioc

theorem affine_budget {t h b K p : ℝ} (ht : 0 < t) (hk : 0 ≤ K) (hp : 0 < p)
    (g f : ℝ → ℝ) (hf : IntegrableOn f (Ioc b (b+t*h)))
    (nn : 0 ≤ f)
    (hs : ∀ᵐ v ∂volume.restrict (Ioc b (b+t*h)), ∀ x ∈ Ioc 0 h, v = b+t*x →
      g x ≤ t*K/p * f v) :
    (∫⁻ x in Ioc 0 h, ENNReal.ofReal (g x)) ≤
      ENNReal.ofReal K * ENNReal.ofReal ((∫ v in Ioc b (b+t*h), f v) / p) := by
  let M := affine_slab ht b h
  have he : MeasurableEmbedding (fun v : ℝ => b+t*v) :=
    (Homeomorph.addLeft b).measurableEmbedding.comp (Homeomorph.mulLeft₀ t ht.ne').measurableEmbedding
  have hc := M.quasiMeasurePreserving.ae (Measure.ae_smul_measure hs (ENNReal.ofReal t⁻¹))
  have nn' : 0 ≤ᵐ[volume.restrict (Ioc b (b+t*h))] f := ae_of_all _ nn
  have bound : (∫⁻ x in Ioc 0 h, ENNReal.ofReal (g x)) ≤
      ∫⁻ x in Ioc 0 h, ENNReal.ofReal (t*K/p) * ENNReal.ofReal (f (b+t*x)) := by
    apply lintegral_mono_ae
    filter_upwards [hc,ae_restrict_mem measurableSet_Ioc] with x hx hi
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t*K/p)]
    exact ENNReal.ofReal_le_ofReal (hx x hi rfl)
  refine bound.trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    M.lintegral_comp_emb he (fun v => ENNReal.ofReal (f v)),lintegral_smul_measure,
    smul_eq_mul,← ofReal_integral_eq_lintegral_ofReal hf nn',
    ← ENNReal.ofReal_mul (inv_pos.mpr ht).le,← ENNReal.ofReal_mul (by positivity : 0 ≤ t*K/p),
    ← ENNReal.ofReal_mul hk]
  congr 1
  field_simp

/-- The two kernel readings are compared at the current finite measure.
    No integrability of the smaller reading is required. -/
theorem local_excess_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} {N : Set ℝ} {a u : ℝ} (m : MeasurableSet N)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (fi : Integrable f μ)
    (fn : 0 ≤ f) (gn : 0 ≤ g) (gone : ∀ y, g y ≤ 1)
    (far : ∀ y ∉ N, g y ≤ u * f y) :
    max (a*(∫ y, g y ∂μ) - u*(a*(∫ y, f y ∂μ))) 0 ≤ a * μ.real N := by
  have h : (∫ y, g y ∂μ) ≤ μ.real N + u * ∫ y, f y ∂μ := by
    have hi : Integrable (N.indicator (1 : ℝ → ℝ)) μ := (integrable_const _).indicator m
    rw [← integral_indicator_one m,← integral_const_mul,← integral_add hi (fi.const_mul _)]
    refine integral_mono_of_nonneg (ae_of_all _ gn) (hi.add (fi.const_mul _)) (ae_of_all _ ?_)
    intro y
    change g y ≤ N.indicator (1 : ℝ → ℝ) y + u * f y
    by_cases hy : y ∈ N
    · rw [indicator_of_mem hy]
      exact (gone y).trans (le_add_of_nonneg_right (mul_nonneg hu (fn y)))
    rw [indicator_of_notMem hy, zero_add]
    exact far y hy
  refine max_le ?_ (mul_nonneg ha measureReal_nonneg)
  linarith only [mul_le_mul_of_nonneg_left h ha]

/-- The concrete instance of holder below is Unified.Local18.clock_holder.
    Its hypotheses are checked here on the restricted spatial integral. -/
theorem rate_from_density {N : Set ℝ} {z S : ℝ → ℝ} {c L j : ℝ}
    (fin : volume N ≠ ∞) (len : volume.real N ≤ L)
    (hc : 0 < c) (hj : 1 ≤ j) (mz : Measurable z) (nz : 0 ≤ z)
    (hi : Integrable S) (ns : 0 ≤ S) (cmp : ∀ᵐ y ∂volume.restrict N, c * z y ^ j ≤ S y)
    (holder : ∀ (W : Measure ℝ) [IsFiniteMeasure W] (f : ℝ → ℝ),
      (∀ᵐ y ∂W, 0 ≤ f y) → Integrable f W → Integrable (fun y => f y ^ j) W →
      (∫ y, f y ∂W) ^ j ≤ (∫ y, f y ^ j ∂W) * W.real univ ^ (j-1)) :
    (∫ y in N, z y)^j ≤ L^(j-1)/c * ∫ y, S y := by
  let W : Measure ℝ := volume.restrict N
  let _ : IsFiniteMeasure W := isFiniteMeasure_restrict.mpr fin
  have iz : Integrable (fun y => z y ^ j) W := by
    refine ((hi.mono_measure (show W ≤ volume from Measure.restrict_le_self)).div_const c).mono_nonneg
      (mz.pow_const _).aestronglyMeasurable (ae_of_all _ fun y => Real.rpow_nonneg (nz y) _) ?_
    filter_upwards [cmp] with y hy
    exact (le_div_iff₀' hc).mpr hy
  have i : Integrable z W := by
    refine ((integrable_const (1:ℝ)).add iz).mono_nonneg mz.aestronglyMeasurable (ae_of_all _ nz)
      (ae_of_all _ fun y => ?_)
    rcases le_total (z y) 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (nz y) _))
    exact (show z y ≤ z y ^ j by simpa using Real.rpow_le_rpow_of_exponent_le h hj).trans
      (le_add_of_nonneg_left zero_le_one)
  have bound : (∫ y, z y ^ j ∂W) ≤ (∫ y, S y) / c := by
    rw [le_div_iff₀' hc,← integral_const_mul]
    refine (integral_mono_ae (iz.const_mul c) hi.integrableOn cmp).trans ?_
    exact setIntegral_le_integral hi (ae_of_all _ ns)
  have length : W.real univ ≤ L := by
    rw [show W = volume.restrict N from rfl,measureReal_restrict_apply_univ]
    exact len
  refine (holder W z (ae_of_all _ nz) i iz).trans ?_
  refine (mul_le_mul bound (Real.rpow_le_rpow measureReal_nonneg length (sub_nonneg.mpr hj))
    (Real.rpow_nonneg measureReal_nonneg _) (div_nonneg (integral_nonneg ns) hc.le)).trans_eq ?_
  ring

theorem calibrated_charge {N : Set ℝ} {z S : ℝ → ℝ} {L c l t a α j e x : ℝ}
    (ht : 0 < t) (hL : 0 < L) (hc : 0 < c) (hl : 0 < l) (he : 0 ≤ e)
    (ha : a*(α-j) = (3-j)/2) (hj : 1 ≤ j)
    (hx : 0 ≤ x) (upper : x ≤ (t^a)⁻¹ * ∫ y in N, z y)
    (nz : 0 ≤ z)
    (cost : (∫ y in N, z y)^j ≤
      (L*Real.sqrt t)^(j-1)/(l*(t^a)⁻¹*c)^α * ∫ y, S y) :
    e * x^j ≤ t * (L^(j-1)/c^α) / l^α * (e * ∫ y, S y) := by
  have nn := integral_nonneg (μ := volume.restrict N) nz
  have pos : 0 < (t^a)⁻¹ := by positivity
  have h := Real.rpow_le_rpow hx upper (zero_le_one.trans hj)
  rw [Real.mul_rpow pos.le nn] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left cost (Real.rpow_nonneg pos.le _))
  rw [← mul_assoc,← mul_div_assoc,clock_scale_identity ht hL hc hl ha] at h'
  exact (mul_le_mul_of_nonneg_left h' he).trans_eq (by ring)

def along (b T : ℝ≥0) (s : ℝ≥0) := b + T*s

theorem along_mono (b T : ℝ≥0) : Monotone (along b T) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h bot_le) _

theorem along_le (b T s : ℝ≥0) : b ≤ along b T s :=
  le_add_of_nonneg_right bot_le

theorem cadlag_along {Y : ℝ≥0 → ℝ} (hy : IsCadlag Y) (b : ℝ≥0) {T : ℝ≥0}
    (ht : 0 < T) : IsCadlag (fun s => Y (along b T s)) := by
  have hc : Continuous (along b T) := continuous_const.add (continuous_const.mul continuous_id)
  have h : StrictMono (along b T) :=
    fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h ht) _
  constructor
  · intro t
    refine (hy.isRightContinuous (along b T t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hc.continuousAt.continuousWithinAt,?_⟩)
    filter_upwards [self_mem_nhdsWithin] with s hs using h (show t < s from hs)
  · intro t
    refine ⟨Y.leftLim (along b T t), (hy.tendsto_nhdsLT_leftLim (along b T t)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt,?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using h (show s < t from hs)

def paid (f : ℝ → ℝ) (b v : ℝ≥0) : ℝ := ∫ y in Ioc (b:ℝ) (v:ℝ), f y

theorem paid_increment {f : ℝ → ℝ} {b s t : ℝ≥0}
    (hb : b ≤ s) (hst : s ≤ t) (hi : IntegrableOn f (Ioc 0 (t:ℝ))) :
    (∫ v in Ioc (s:ℝ) (t:ℝ), f v) = paid f b t - paid f b s := by
  have hl : (b:ℝ) ≤ s := NNReal.coe_le_coe.mpr hb
  have hd : Ioc (b:ℝ) (t:ℝ) \ Ioc (b:ℝ) (s:ℝ) = Ioc (s:ℝ) (t:ℝ) := by
    ext v
    simp only [mem_Ioc,Set.mem_sdiff]
    grind
  rw [← hd]
  exact setIntegral_sdiff measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_left b.coe_nonneg))
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst))

theorem paid_path {b T S : ℝ≥0} {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioc 0 (along b T S : ℝ))) :
    Continuous (fun s => paid f b (along b T (min S s))) := by
  let A := Ioc 0 (along b T S : ℝ)
  have hg : Integrable (A.indicator f) := (integrable_indicator_iff measurableSet_Ioc).mpr hi
  have c : Continuous (fun s => (along b T (min S s) : ℝ)) := by
    unfold along
    fun_prop
  refine ((hg.continuous_primitive (b:ℝ)).comp c).congr ?_
  intro s
  simp only [Function.comp_apply,intervalIntegral.integral_of_le
    (NNReal.coe_le_coe.mpr (along_le b T (min S s)))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  exact indicator_of_mem (show v ∈ A from ⟨b.coe_nonneg.trans_lt hv.1,
    hv.2.trans (NNReal.coe_le_coe.mpr (along_mono b T (min_le_left ..)))⟩) _

/-- Effective density for a mixed driver: the driver coefficient is mix^γ. -/
def mix (j : ℝ) (x u : ℝ≥0) : ℝ≥0 := (x^j - u^j)^(j⁻¹)

theorem mix_meas {B : Type*} [MeasurableSpace B] {x u : B → ℝ≥0}
    (hx : Measurable x) (hu : Measurable u) (j : ℝ) :
    Measurable (fun p => mix j (x p) (u p)) :=
  ((hx.pow_const j).sub (hu.pow_const j)).pow_const _

theorem mix_power {j : ℝ} (hj : 1 ≤ j) (x u : ℝ≥0) :
    (mix j x u : ℝ)^j = max ((x:ℝ)^j-(u:ℝ)^j) 0 := by
  have hp := zero_lt_one.trans_le hj
  rw [mix,NNReal.coe_rpow,Real.rpow_inv_rpow (NNReal.coe_nonneg _) hp.ne',NNReal.coe_sub_def,
    NNReal.coe_rpow,NNReal.coe_rpow]

theorem mix_le {j : ℝ} (hj : 1 ≤ j) (x u : ℝ≥0) : (mix j x u : ℝ) ≤ x := by
  apply (Real.rpow_le_rpow_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (zero_lt_one.trans_le hj)).mp
  rw [mix_power hj]
  exact max_le (sub_le_self _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

theorem mix_add {j : ℝ} (hj : 1 ≤ j) (x u : ℝ≥0) : (x:ℝ) ≤ (u:ℝ) + mix j x u := by
  rcases le_total (x:ℝ) (u:ℝ) with h | h
  · exact h.trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))
  rw [← sub_le_iff_le_add']
  apply (Real.rpow_le_rpow_iff (sub_nonneg.mpr h) (NNReal.coe_nonneg _) (zero_lt_one.trans_le hj)).mp
  rw [mix_power hj]
  have b := gap_power_bound (NNReal.coe_nonneg u) (sub_nonneg.mpr h) hj
  rw [add_sub_cancel] at b
  exact b.trans (le_max_left _ _)

theorem density_charge {μ : Measure ℝ} [IsFiniteMeasure μ] {y : ℝ → ℝ≥0}
    (hy : Measurable y) (e : μ = volume.withDensity (fun x => (y x : ℝ≥0∞)))
    {A : Set ℝ} (hA : MeasurableSet A) :
    IntegrableOn (fun x => (y x : ℝ)) A ∧ μ.real A = ∫ x in A, (y x : ℝ) := by
  have h : μ A = ∫⁻ x in A, (y x : ℝ≥0∞) := by rw [e,withDensity_apply _ hA]
  have i := integrable_toReal_of_lintegral_ne_top
    (hy.coe_nnreal_ennreal.aemeasurable (μ := volume.restrict A))
    (h.symm ▸ measure_ne_top μ A : (∫⁻ x in A, (y x : ℝ≥0∞)) ≠ ∞)
  simp only [ENNReal.coe_toReal] at i
  refine ⟨i,?_⟩
  have k := ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => (y x).coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at k
  rw [Measure.real,h,← k,ENNReal.toReal_ofReal (integral_nonneg fun x => (y x).coe_nonneg)]

theorem mix_charge {μ ν δ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure δ] {x u : ℝ → ℝ≥0} {j : ℝ} (hj : 1 ≤ j)
    (mx : Measurable x) (mu : Measurable u) (split : μ = ν + δ)
    (ex : μ = volume.withDensity (fun y => (x y : ℝ≥0∞)))
    (eu : ν = volume.withDensity (fun y => (u y : ℝ≥0∞)))
    {A : Set ℝ} (hA : MeasurableSet A) :
    δ.real A ≤ ∫ y in A, (mix j (x y) (u y) : ℝ) := by
  obtain ⟨ix,bx⟩ := density_charge mx ex hA
  obtain ⟨iu,bu⟩ := density_charge mu eu hA
  have iv : IntegrableOn (fun y => (mix j (x y) (u y) : ℝ)) A :=
    ix.mono_nonneg (NNReal.continuous_coe.measurable.comp (mix_meas mx mu j)).aestronglyMeasurable
      (ae_of_all _ fun y => NNReal.coe_nonneg _) (ae_of_all _ fun y => mix_le hj _ _)
  have b := integral_mono ix (iu.add iv) (fun y => mix_add hj (x y) (u y))
  simp only [Pi.add_apply] at b
  rw [integral_add iu iv,← bx,← bu,split,measureReal_add_apply] at b
  exact (add_le_add_iff_left _).mp b

end SHEUnified.Group19
end

#check @SHEUnified.Group19.collar
#print axioms SHEUnified.Group19.collar
#check @SHEUnified.Group19.collar_outside
#print axioms SHEUnified.Group19.collar_outside
#check @SHEUnified.Group19.collar_move
#print axioms SHEUnified.Group19.collar_move
#check @SHEUnified.Group19.collar_volume
#print axioms SHEUnified.Group19.collar_volume
#check @SHEUnified.Group19.collar_direction
#print axioms SHEUnified.Group19.collar_direction
#check @SHEUnified.Group19.half_sqrt_le
#print axioms SHEUnified.Group19.half_sqrt_le
#check @SHEUnified.Group19.gap_power_bound
#print axioms SHEUnified.Group19.gap_power_bound
#check @SHEUnified.Group19.clock_scale_identity
#print axioms SHEUnified.Group19.clock_scale_identity
#check @SHEUnified.Group19.affine_slab
#print axioms SHEUnified.Group19.affine_slab
#check @SHEUnified.Group19.affine_budget
#print axioms SHEUnified.Group19.affine_budget
#check @SHEUnified.Group19.local_excess_bound
#print axioms SHEUnified.Group19.local_excess_bound
#check @SHEUnified.Group19.rate_from_density
#print axioms SHEUnified.Group19.rate_from_density
#check @SHEUnified.Group19.calibrated_charge
#print axioms SHEUnified.Group19.calibrated_charge
#check @SHEUnified.Group19.along
#print axioms SHEUnified.Group19.along
#check @SHEUnified.Group19.along_mono
#print axioms SHEUnified.Group19.along_mono
#check @SHEUnified.Group19.along_le
#print axioms SHEUnified.Group19.along_le
#check @SHEUnified.Group19.cadlag_along
#print axioms SHEUnified.Group19.cadlag_along
#check @SHEUnified.Group19.paid
#print axioms SHEUnified.Group19.paid
#check @SHEUnified.Group19.paid_increment
#print axioms SHEUnified.Group19.paid_increment
#check @SHEUnified.Group19.paid_path
#print axioms SHEUnified.Group19.paid_path
#check @SHEUnified.Group19.mix
#print axioms SHEUnified.Group19.mix
#check @SHEUnified.Group19.mix_meas
#print axioms SHEUnified.Group19.mix_meas
#check @SHEUnified.Group19.mix_power
#print axioms SHEUnified.Group19.mix_power
#check @SHEUnified.Group19.mix_le
#print axioms SHEUnified.Group19.mix_le
#check @SHEUnified.Group19.mix_add
#print axioms SHEUnified.Group19.mix_add
#check @SHEUnified.Group19.density_charge
#print axioms SHEUnified.Group19.density_charge
#check @SHEUnified.Group19.mix_charge
#print axioms SHEUnified.Group19.mix_charge
