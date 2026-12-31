import Unified.Theory12.HeatAbsorbedProfileNet
import Unified.Theory12.HeatAbsorbedProfileTail
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

variable {A : Set (ℝ → ℝ)} {n : ℕ}

theorem cut_mass (n : ℕ) : ∃ c > (0:ℝ), ∀ g : ℝ → ℝ, Integrable g → 0 ≤ᵐ[volume] g →
    (∫ x, |(box n).indicator g x|) ≤ c * mass128 g := by
  obtain ⟨z,_,hz⟩ := (show IsCompact (box n) from isCompact_Icc).exists_isMinOn
    ⟨0,neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩
    (continuous_heatKernel (by norm_num : (0:ℝ)<128)).continuousOn
  have pos := heatKernel_pos (by norm_num : (0:ℝ)<128) z
  refine ⟨_,inv_pos.mpr pos,fun g hg hp => ?_⟩
  rw [le_inv_mul_iff₀ pos,← integral_const_mul]
  apply integral_mono_ae ((hg.indicator (show MeasurableSet (box n) from measurableSet_Icc)).abs.const_mul _)
    (mass_int hg)
  filter_upwards [hp] with x hx
  change 0 ≤ g x at hx
  by_cases e : x ∈ box n
  · rw [indicator_of_mem e,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (hz e) hx
  rw [indicator_of_notMem e,abs_zero,mul_zero]
  exact mul_nonneg (heatKernel_nonneg _ _) hx

theorem cut_error (hI : IsCompact I) (hn : 4 ≤ (n:ℝ)) (hx : ∀ x ∈ I, 2*|x| ≤ n)
    (hg : Integrable g) (hp : 0 ≤ᵐ[volume] g) (hs : 0 < s) (ht : s ≤ 1/2)
    (hu : Integrable u) :
    (∫ x in I, |heat s g x-u x|) ≤ (∫ x in I, |heat s ((box n).indicator g) x-u x|) +
      volume.real I * (Real.sqrt 128 * Real.sqrt s * mass128 g) := by
  have hi := hg.indicator (show MeasurableSet (box n) from measurableSet_Icc)
  have a : Integrable (fun x => |heat s ((box n).indicator g) x-u x|) :=
    ((heat_int hi hs.le).sub hu).abs
  rw [← smul_eq_mul,← setIntegral_const,← integral_add a.restrict
    (integrableOn_const hI.measure_lt_top.ne)]
  refine integral_mono_ae ((heat_int hg hs.le).sub hu).abs.restrict
    (a.restrict.add (integrableOn_const hI.measure_lt_top.ne)) ?_
  filter_upwards [ae_restrict_mem hI.measurableSet] with x e
  exact (abs_sub_le _ _ _).trans ((add_le_add_left (cut_tail hg hp hn hs ht (hx x e))
    _).trans_eq (add_comm _ _))

theorem small_window {p : ℝ → Prop} (e : ∀ᶠ s in 𝓝[>] (0:ℝ), p s) :
    ∃ δ > 0, ∀ s ∈ Ioc (0:ℝ) δ, p s := by
  obtain ⟨d,hd,l⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  exact ⟨d/2,half_pos hd,fun s h => l ⟨h.1,h.2.trans_lt (half_lt_self hd)⟩⟩

end HAP
open HAP
variable {A : Set (ℝ → ℝ)} {I : Set ℝ} {M ε : ℝ}

theorem d_heat_local_mass (hI : IsCompact I) :
    ∃ C > (0:ℝ), ∀ g : ℝ → ℝ, Integrable g → 0 ≤ᵐ[volume] g →
      ∀ s ∈ Ioc (0:ℝ) (1/2), (∫ x in I, heat s g x) ≤ C * mass128 g := by
  obtain ⟨n,hn,hx⟩ := large_box hI
  obtain ⟨c,hc,b⟩ := cut_mass n
  refine ⟨c+volume.real I*Real.sqrt 128,add_pos_of_pos_of_nonneg hc (by positivity),?_⟩
  intro g hg hp s hs
  have a := hg.indicator (show MeasurableSet (box n) from measurableSet_Icc)
  have l := cut_error hI hn hx hg hp hs.1 hs.2 (integrable_zero ℝ ℝ volume)
  simp only [Pi.zero_apply,sub_zero] at l
  have u := (setIntegral_le_integral (s:=I) (heat_int a hs.1.le).abs
    (ae_of_all _ fun _ => abs_nonneg _)).trans ((contract a hs.1.le).trans (b g hg hp))
  have v := Real.sqrt_le_one.mpr (show s ≤ 1 from hs.2.trans (by norm_num))
  refine (integral_mono (heat_int hg hs.1.le).restrict (heat_int hg hs.1.le).abs.restrict
    (fun x => le_abs_self _)).trans (l.trans ?_)
  rw [add_mul,mul_assoc (volume.real I)]
  exact add_le_add u (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) v) (mass_pos hp)) measureReal_nonneg)

theorem d_heat_uniform (hI : IsCompact I) (ha : ∀ g ∈ A, Integrable g ∧
    0 ≤ᵐ[volume] g ∧ mass128 g ≤ M) (hc : localCompact A) (he : 0 < ε) :
    ∃ δ > 0, ∀ g ∈ A, ∀ s ∈ Icc (0:ℝ) δ, (∫ x in I, |heat s g x-g x|) ≤ ε := by
  obtain ⟨n,hn,hx⟩ := large_box hI
  have m : MeasurableSet (box n) := measurableSet_Icc
  have p := net hI (fun _ h => by
    obtain ⟨g,hg,rfl⟩ := h
    exact (ha _ hg).1.indicator m) (hc n) (half_pos he)
  have l : Tendsto (fun s : ℝ => volume.real I * (Real.sqrt 128 * Real.sqrt s * M))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => volume.real I *
      (Real.sqrt 128 * Real.sqrt s * M)) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨δ,hd,h⟩ := small_window (p.and ((l.eventually (gt_mem_nhds (half_pos he))).and
    ((eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds)))
  refine ⟨δ,hd,fun g hg s hs => ?_⟩
  rcases hs.1.eq_or_lt with e|e
  · simp [← e,heat,he.le]
  obtain ⟨a,b,c⟩ := h s ⟨e,hs.2⟩
  obtain ⟨i,j,k⟩ := ha _ hg
  have d := a _ (mem_image_of_mem _ hg)
  have eq : (∫ x in I, |heat s ((box n).indicator g) x - g x|) =
      ∫ x in I, |heat s ((box n).indicator g) x - (box n).indicator g x| := by
    apply setIntegral_congr_fun hI.measurableSet
    intro x ex
    simp only [indicator_of_mem (in_box (hx x ex))]
  rw [← eq] at d
  refine (cut_error hI hn hx i j e c i).trans ?_
  exact (add_le_add d ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k
    (by positivity : 0 ≤ Real.sqrt 128 * Real.sqrt s)) measureReal_nonneg).trans b.le)).trans_eq
      (add_halves ε)

end Unified.Theory12
