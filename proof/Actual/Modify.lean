import Actual.GridRisk
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {S : ℝ → Ω → ℝ}
    {K n : ℕ} {j : ℤ} {x z r q L H : ℝ}

theorem get_rate (hq : 0 < q) (hH : 1 < H*q) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 2 * ((1/2:ℝ) ^ H / r)^q < 1 := by
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_iff₀ hq).mpr hH)
  have hs : 0 < (1/2:ℝ) := by norm_num
  have hs' : (1/2:ℝ) < 1 := by norm_num
  refine ⟨(1/2:ℝ)^(H-b),by positivity, Real.rpow_lt_one hs.le hs' (by linarith),?_⟩
  rw [← Real.rpow_sub hs,sub_sub_cancel,← Real.rpow_mul hs.le]
  have := Real.rpow_lt_rpow_of_exponent_gt hs hs' ((div_lt_iff₀ hq).mp hb)
  rw [Real.rpow_one] at this
  linarith

theorem regular_ae (h : modulus P S q H L) (hq : 0 < q) (hL : 0 ≤ L)
    (hr : 0 < r) (hs : 2 * ((1/2:ℝ) ^ H / r)^q < 1) :
    ∀ᵐ ω ∂P, regular (fun x => S x ω) r := by
  apply ae_all_iff.mpr
  intro K
  let A := fun n => {ω | ¬ uniformStep K n r (fun x => S x ω)}
  have he : (∑' n, P (A n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (many_edges h hq hL hr K))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hs).mul_left _)]
    exact ENNReal.ofReal_ne_top
  simpa [A] using ae_eventually_notMem he

def version (S : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) := modification (fun y => S y ω) x

theorem version_meas (hm : ∀ x, Measurable (S x)) :
    Measurable (Function.uncurry (version S)) := by
  let g := fun n (z : ℝ × Ω) => S (sampleAt n (left n z.1)) z.2
  suffices ∀ n, Measurable (g n) from Measurable.limsup this
  intro n
  have hl : Measurable (fun z : ℝ × Ω => left n z.1) := by unfold left; fun_prop
  have hs : Measurable fun p : ℤ × Ω => S (sampleAt n p.1) p.2 :=
    measurable_from_prod_countable_right fun i => hm (sampleAt n i)
  exact hs.comp (hl.prodMk measurable_snd)

theorem version_ae (h : modulus P S q H L) (hq : 0 < q) (hL : 0 ≤ L) (hH : 1 < H*q) :
    (∀ᵐ ω ∂P, Continuous (fun x => version S x ω)) ∧
      ∀ x, version S x =ᵐ[P] S x := by
  obtain ⟨r,hr,hr',hs⟩ := get_rate hq hH
  have hav := regular_ae h hq hL hr hs
  refine ⟨hav.mono (fun ω hω => mod_cont hr.le hr' hω),fun x => ?_⟩
  have hp : 0 < H := pos_of_mul_pos_left (zero_lt_one.trans hH) hq.le
  let y := fun n => sampleAt n (left n x)
  have hδ : Tendsto (fun n => |y n - x|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _)
      _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro n
    have he := left_bounds x n
    unfold y
    rw [abs_of_nonpos (sub_nonpos.mpr he.1)]
    linarith [he.2]
  have ht : Tendsto (fun n => ENNReal.ofReal (L * |y n-x|^H)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using ENNReal.tendsto_ofReal
      ((hδ.rpow_const (Or.inr hp.le)).const_mul L)
  have hl : TendstoInMeasure P (fun n => S (y n)) atTop (S x) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hq).ne'
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
        (fun n => h (y n) x))
  obtain ⟨k,hk,ha⟩ := hl.exists_seq_tendsto_ae
  filter_upwards [hav,ha] with ω hw hv
  exact tendsto_nhds_unique ((mod_limit hr.le hr' hw x).comp hk.tendsto_atTop) hv

end SHEClosed.Actual.Regularity
