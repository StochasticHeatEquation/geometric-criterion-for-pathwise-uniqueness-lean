import L14Gap.Hybrid
import Group12Main.TerminalSpectral
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal SHEUnified.Group12.Increment
namespace SHEUnified.L14Gap
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ b k s t a d : ℝ} {μ ν : FM} {K : Law}
local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000


def relativePrice (K : Law) (D : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ r : ℝ, 0 < r ∧ ∀ x y : FM,
  x ≠ 0 → y ≠ 0 → mom y 4 < 1 → mom y 4 < r → mom y 4 ^ (1/4:ℝ) < mom x 4 →
    ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧
      p.map Prod.fst = K 1 (x+y) ∧ p.map Prod.snd = K 1 x ∧
      (∀ᵐ z ∂p, z ∈ ordered) ∧
      p.real {z | a * mom y 4 < mom z.1 D - mom z.2 D} ≤ a

theorem push_tiny (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (ht : 0 < t) (et : 1-b=t) (es : t*s=b)
    (le : ν.toMeasure ≤ μ.toMeasure) (ne : μ ≠ ν)
    {η : ℝ} (he : 0 < η) (ha : a ≤ η^8)
    (price : s ^ (-powerIndex α γ) * (a*d) ≤ η^8 * gap μ ν)
    {p : Measure (FM × FM)} [IsProbabilityMeasure p]
    (mx : p.map Prod.fst = K 1 (focus t (powerIndex α γ) 0 μ))
    (mu : p.map Prod.snd = K 1 (focus t (powerIndex α γ) 0 ν))
    (ord : ∀ᵐ z ∂p, z ∈ ordered)
    (low : p.real {z | a*d < mom z.1 (s*128) - mom z.2 (s*128)} ≤ a) :
    weakStep K (powerIndex α γ) b η μ ν := by
  let k := powerIndex α γ
  let J := rescaled K k t
  let f := fun z : FM × FM => (focus s k 0 z.1,focus s k 0 z.2)
  have mf : Measurable f := ((focus_meas s k 0).comp measurable_fst).prodMk
    ((focus_meas s k 0).comp measurable_snd)
  have law := restore_law (actual_scaling actual) ht hs et es
  have x : (p.map f).map Prod.fst = full K k b μ := by
    rw [← law,Measure.map_map measurable_fst mf,full,Kernel.map_apply _ (focus_meas _ _ _)]
    change _ = (K 1 (focus t k 0 μ)).map _
    rw [← mx,Measure.map_map (focus_meas _ _ _) measurable_fst]
    rfl
  have u : (p.map f).map Prod.snd = full K k b ν := by
    rw [← law,Measure.map_map measurable_snd mf,full,Kernel.map_apply _ (focus_meas _ _ _)]
    change _ = (K 1 (focus t k 0 ν)).map _
    rw [← mu,Measure.map_map (focus_meas _ _ _) measurable_snd]
    rfl
  have op : ∀ᵐ z ∂p.map f, z ∈ ordered :=
    (ae_map_iff mf.aemeasurable ordered_closed.measurableSet).mpr
      (ord.mono fun z hz => ordered_focus_difference (ordered_sum hz) s k)
  have pr := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable (μ:=p)).mpr inferInstance
  let G := {z : FM × FM | mom z.1 128 - mom z.2 128 ≤ η^8 * gap μ ν}
  have hw : (0:ℝ) < 128 := by norm_num
  have mm := moment_meas hw
  have mg : MeasurableSet G := measurableSet_le ((mm.comp measurable_fst).sub
    (mm.comp measurable_snd)) measurable_const
  refine ⟨p.map f,pr,x,u,op,G,mg,?_,?_⟩
  · have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
    have heat := fun ξ => ((actual_states actual).1 ξ).heat b bi
    have int := (distance_mean bi (heat μ) (heat ν) measurable_fst measurable_snd x u le op).1
    refine le_trans (b:=∫ _z in G, η^8 * gap μ ν ∂p.map f) ?_ ?_
    · apply integral_mono_ae int.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_of_ae op,ae_restrict_mem mg] with z ho hg
      exact (ordered_variation ho hw).trans_le hg
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (gap_pos ne).le)
      ((measureReal_mono (subset_univ G)).trans_eq probReal_univ)
  rw [map_measureReal_apply mf mg.compl]
  refine (measureReal_mono ?_).trans (low.trans ha)
  intro z hz
  change a*d < mom z.1 (s*128) - mom z.2 (s*128)
  apply lt_of_not_ge
  intro h
  apply hz
  change mom (focus s k 0 z.1) 128 - mom (focus s k 0 z.2) 128 ≤ _
  rw [focus_probe hs hw,focus_probe hs hw,← mul_sub]
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le _)).trans price

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.push_tiny
