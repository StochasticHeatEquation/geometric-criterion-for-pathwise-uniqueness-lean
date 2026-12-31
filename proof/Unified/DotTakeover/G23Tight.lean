import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
namespace G23
open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- A common modulus upgrades pointwise convergence on a compact set.
The compact set may be empty. -/
theorem compact_error {E F : Type*} [MetricSpace E] [MetricSpace F] {γ : ℝ}
    (hg : 0 < γ) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ n x y, dist (f n x) (f n y) ≤ dist x y ^ γ)
    (hh : ∀ x y, dist (g x) (g y) ≤ dist x y ^ γ)
    (pt : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {K : Set E} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, dist (f n x) (g x) ≤ ε := by
  have hlim : Tendsto (fun t : ℝ => t ^ γ) (𝓝 0) (𝓝 0) :=
    tendsto_id.rpow_const_nhds_zero hg
  obtain ⟨δ,hδ,modu⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε/3) (by positivity)
  obtain ⟨s,_,hs,cov⟩ := finite_cover_balls_of_compact hk hδ
  have small : ∀ᶠ n in atTop, ∀ y ∈ s, dist (f n y) (g y) < ε/3 :=
    hs.eventually_all.mpr (fun y _ => Metric.tendsto_nhds.mp (pt y) _ (by positivity))
  filter_upwards [small] with n hn
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (cov hx)
  have a : dist x y ^ γ < ε/3 := by
    have m := modu (show dist (dist x y) (0:ℝ) < δ by
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using
        (show dist x y < δ from hd))
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (Real.rpow_nonneg dist_nonneg γ)] using m
  have b := hh y x
  rw [dist_comm y x] at b
  linarith only [dist_triangle (f n x) (f n y) (g x),
    dist_triangle (f n y) (g y) (g x),hf n x y,hn y hy,a,b]

/-- Works for varying probability spaces. The outer-measure comparison
    even permits merely a.e. measurable input maps. -/
theorem tight_error {E F : Type*} [MetricSpace E] [MeasurableSpace E] [MetricSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (V : ∀ n, Ω n → E) (hv : ∀ n, AEMeasurable (V n) (P n))
    (tight : IsTightMeasureSet (Set.range (fun n => (P n).map (V n))))
    {γ : ℝ} (hg : 0 < γ) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ n x y, dist (f n x) (f n y) ≤ dist x y ^ γ)
    (hh : ∀ x y, dist (g x) (g y) ≤ dist x y ^ γ)
    (pt : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P n {ω | ε < dist (f n (V n ω)) (g (V n ω))}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨K,hk,small⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight η hη
  filter_upwards [compact_error hg f g hf hh pt hk he] with n hn
  refine le_trans (measure_mono ?_) ((Measure.le_map_apply (hv n) Kᶜ).trans
    (small _ ⟨n,rfl⟩))
  exact fun ω hω hK => (not_lt_of_ge (hn (V n ω) hK)) hω

/-- Only heights >= 0 enter. Measurability is stated for the canonical
    extension pulled back along the continuous positive-part projection. -/
structure Coeff (γ : ℝ) where
  val : ℝ → ℝ → ℝ
  meas : Measurable (fun p : ℝ × ℝ => val p.1 (max p.2 0))
  zero : ∀ y, val y 0 = 0
  holder : ∀ y a b, 0 ≤ a → 0 ≤ b → |val y a - val y b| ≤ |a-b| ^ γ

namespace Coeff
variable {γ : ℝ} {S : Type*} [MeasurableSpace S] {μ : Measure S}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

def field (c : Coeff γ) (y : S → ℝ) (u : S → ℝ) (s : S) : ℝ :=
  c.val (y s) (max (u s) 0)

theorem difference (c : Coeff γ) (hg : 0 < γ) (y u v : S → ℝ) (s : S) :
    ‖c.field y u s - c.field y v s‖ ≤ ‖u s-v s‖ ^ γ := by
  simp only [field, Real.norm_eq_abs]
  exact (c.holder _ _ _ (le_max_right _ _) (le_max_right _ _)).trans
    (Real.rpow_le_rpow (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _) hg.le)

theorem growth (c : Coeff γ) (hg : 0 < γ) (y u : S → ℝ) (s : S) :
    ‖c.field y u s‖ ≤ ‖u s‖ ^ γ := by
  simpa only [field,max_self,c.zero,sub_zero] using c.difference hg y u (fun _ => 0) s

theorem field_meas (c : Coeff γ) {y : S → ℝ} (hy : Measurable y) (u : Lp ℝ q μ) :
    Measurable (c.field y u) :=
  c.meas.comp (hy.prodMk (Lp.stronglyMeasurable u).measurable)

theorem field_mem (c : Coeff γ) (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ)
    {y : S → ℝ} (hy : Measurable y) (u : Lp ℝ q μ) : MemLp (c.field y u) p μ := by
  have h0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  rw [memLp_iff_eLpNorm_of_ne_zero h0]
  refine lt_of_le_of_lt (b := eLpNorm (fun s => ‖u s‖ ^ γ) p μ)
    (eLpNorm_mono_ae (c.field_meas hy u).aestronglyMeasurable ?_) ?_
  · filter_upwards with s
    rw [Real.norm_eq_abs (‖u s‖ ^ γ),abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact c.growth hg y u s
  · rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable u) hg,← eq]
    exact ENNReal.rpow_lt_top_of_nonneg hg.le (Lp.eLpNorm_ne_top u)

def lift (c : Coeff γ) (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ)
    {y : S → ℝ} (hy : Measurable y) (u : Lp ℝ q μ) : Lp ℝ p μ :=
  (c.field_mem hg eq hy u).toLp _

theorem lift_ae (c : Coeff γ) (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ)
    {y : S → ℝ} (hy : Measurable y) (u : Lp ℝ q μ) :
    ⇑(c.lift hg eq hy u) =ᵐ[μ] c.field y u :=
  (c.field_mem hg eq hy u).coeFn_toLp

theorem lift_dist (c : Coeff γ) (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ)
    {y : S → ℝ} (hy : Measurable y) (u v : Lp ℝ q μ) :
    dist (c.lift hg eq hy u) (c.lift hg eq hy v) ≤ dist u v ^ γ := by
  rw [Lp.dist_def,Lp.dist_def,ENNReal.toReal_rpow]
  have a := (Lp.memLp u).sub (Lp.memLp v)
  have b := ENNReal.rpow_lt_top_of_nonneg hg.le a.eLpNorm_ne_top
  apply ENNReal.toReal_mono b.ne
  have id : eLpNorm (fun s => ‖(⇑u - ⇑v) s‖ ^ γ) p μ =
      eLpNorm (⇑u - ⇑v) q μ ^ γ := by
    rw [eLpNorm_norm_rpow _ a.aestronglyMeasurable hg,← eq]
  rw [← id]
  apply eLpNorm_mono_ae ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
  filter_upwards [c.lift_ae hg eq hy u,c.lift_ae hg eq hy v] with s hu hv
  simp only [Pi.sub_apply,hu,hv]
  rw [Real.norm_eq_abs (‖u s - v s‖ ^ γ),abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact c.difference hg y u v s

theorem lift_tendsto (c : ℕ → Coeff γ) (b : Coeff γ)
    (pt : ∀ y r, 0 ≤ r → Tendsto (fun n => (c n).val y r) atTop (𝓝 (b.val y r)))
    (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ) (hp : p ≠ ∞)
    {y : S → ℝ} (hy : Measurable y) (u : Lp ℝ q μ) :
    Tendsto (fun n => (c n).lift hg eq hy u) atTop (𝓝 (b.lift hg eq hy u)) := by
  have p0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have q0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ q))
  have qt : q ≠ ∞ := by rw [eq]; exact ENNReal.mul_ne_top hp ENNReal.ofReal_ne_top
  have pp := ENNReal.toReal_pos p0 hp
  have qp : q.toReal = γ * p.toReal := by rw [eq,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hg.le,mul_comm]
  let D : ℕ → S → ℝ := fun n => (c n).field y u - b.field y u
  let F := fun n s => ‖D n s‖ ^ p.toReal
  have dmem (n : ℕ) : MemLp (D n) p μ :=
    ((c n).field_mem hg eq hy u).sub (b.field_mem hg eq hy u)
  have dom (n : ℕ) : ∀ᵐ s ∂μ, ‖F n s‖ ≤ 2 ^ p.toReal * ‖u s‖ ^ q.toReal := by
    filter_upwards with s
    have le : ‖D n s‖ ≤ 2 * ‖u s‖ ^ γ := by
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add ((c n).growth hg y u s) (b.growth hg y u s)
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),qp,
      Real.rpow_mul (norm_nonneg _),← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) le pp.le
  have conv : ∀ᵐ s ∂μ, Tendsto (fun n => F n s) atTop (𝓝 0) := by
    filter_upwards with s
    have ht : Tendsto (fun n => D n s) atTop (𝓝 0) := by
      simpa only [D,Pi.sub_apply,field,sub_self] using
        (pt (y s) (max (u s) 0) (le_max_right _ _)).sub
          (tendsto_const_nhds (x := b.val (y s) (max (u s) 0)))
    have hn : Tendsto (fun n => ‖D n s‖) atTop (𝓝 0) := by simpa using ht.norm
    exact hn.rpow_const_nhds_zero pp
  have lim : Tendsto (fun n => ∫ s, F n s ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0:ℝ))
        (fun s => 2 ^ p.toReal * ‖u s‖ ^ q.toReal)
        (fun n => ((dmem n).integrable_norm_rpow p0 hp).aestronglyMeasurable)
        (((Lp.memLp u).integrable_norm_rpow q0 qt).const_mul _) dom conv)
  rw [tendsto_iff_dist_tendsto_zero]
  refine (lim.rpow_const_nhds_zero (inv_pos.mpr pp)).congr' ?_
  filter_upwards with n
  have e : (⇑((c n).lift hg eq hy u) - ⇑(b.lift hg eq hy u)) =ᵐ[μ] D n :=
    ((c n).lift_ae hg eq hy u).sub (b.lift_ae hg eq hy u)
  rw [Lp.dist_def,eLpNorm_congr_ae e,MemLp.eLpNorm_eq_integral_rpow_norm p0 hp (dmem n),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)) _)]

theorem tight_coefficient_error (c : ℕ → Coeff γ) (b : Coeff γ)
    (pt : ∀ y r, 0 ≤ r → Tendsto (fun n => (c n).val y r) atTop (𝓝 (b.val y r)))
    (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ) (hp : p ≠ ∞)
    {y : S → ℝ} (hy : Measurable y)
    [MeasurableSpace (Lp ℝ q μ)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (V : ∀ n, Ω n → Lp ℝ q μ) (hv : ∀ n, AEMeasurable (V n) (P n))
    (tight : IsTightMeasureSet (Set.range (fun n => (P n).map (V n))))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P n {ω | ε < ‖(c n).lift hg eq hy (V n ω) -
      b.lift hg eq hy (V n ω)‖}) atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using tight_error P V hv tight hg
    (fun n => (c n).lift hg eq hy) (b.lift hg eq hy)
    (fun n => (c n).lift_dist hg eq hy) (b.lift_dist hg eq hy)
    (lift_tendsto c b pt hg eq hp hy) he

#print axioms lift_ae
#print axioms lift_dist
#print axioms lift_tendsto
#print axioms tight_coefficient_error
end Coeff
end G23
