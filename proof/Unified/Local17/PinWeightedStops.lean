/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Stops.lean. -/
import Unified.Local17.PinWeightedAbsorb
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

abbrev Slice := ℝ × ℝ → ℝ≥0
def before (s : ℝ) := {p : ℝ × ℝ | p.1 < s}

def part (a j x : ℝ) (u : Slice) (n : ℕ) (r : ℚ) :=
  {p : ℝ × ℝ | p.1 < r ∧ (r:ℝ) ≤ 1-1/((n:ℝ)+1) ∧ clock a j x u (before r) < n}

def active (a j x : ℝ) (u : Slice) (n : ℕ) := ⋃ r : ℚ, part a j x u n r

def stopped (a j x : ℝ) (u : Slice) (n : ℕ) := clock a j x u (active a j x u n)

theorem active_directed (a j x : ℝ) (u : Slice) (n : ℕ) :
    Directed (· ⊆ ·) (part a j x u n) := by
  intro i k
  have h (r s : ℚ) (hrs : r ≤ s) :
      part a j x u n r ⊆ part a j x u n s ∨ part a j x u n s ⊆ part a j x u n r := by
    by_cases he : (part a j x u n s).Nonempty
    · obtain ⟨p,hp⟩ := he
      exact Or.inl fun _ h => ⟨h.1.trans_le (by exact_mod_cast hrs),hp.2⟩
    · exact Or.inr fun p hp => (he ⟨p,hp⟩).elim
  have hh := (le_total i k).elim (h i k) (fun h' => (h k i h').symm)
  exact hh.elim (fun h => ⟨k,h,Subset.rfl⟩) (fun h => ⟨i,Subset.rfl,h⟩)

theorem stopped_le (a j x : ℝ) (u : Slice) (n : ℕ) : stopped a j x u n ≤ n := by
  unfold stopped clock active
  rw [setLIntegral_iUnion_of_directed _ (active_directed _ _ _ _ _)]
  apply iSup_le
  intro r
  by_cases h : (part a j x u n r).Nonempty
  · obtain ⟨p,hp⟩ := h
    exact le_trans (lintegral_mono_set (show part a j x u n r ⊆ before r from fun _ h => h.1)) hp.2.2.le
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem active_mono (a j x : ℝ) (u : Slice) : Monotone (active a j x u) := by
  intro n k h
  apply iUnion_mono
  intro r p hp
  have hn : (n:ℝ) ≤ k := by exact_mod_cast h
  exact ⟨hp.1, hp.2.1.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left hn 1)) _), hp.2.2.trans_le (by exact_mod_cast h)⟩

theorem stopped_mono (a j x : ℝ) (u : Slice) : Monotone (stopped a j x u) :=
  fun _ _ h => lintegral_mono_set (active_mono _ _ _ _ h)

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Slice}

theorem measurable_cost (a j x : ℝ) (hu : Measurable (Function.uncurry U)) :
    Measurable (fun p : Ω × ℝ × ℝ => cost a j x (U p.1) p.2) :=
  (((measurable_w x).comp measurable_snd).ennreal_ofReal.pow_const a).mul
    (hu.coe_nnreal_ennreal.pow_const j)

theorem measurable_stopped (a j x : ℝ) (hu : Measurable (Function.uncurry U)) (n : ℕ) :
    Measurable (fun ω => stopped a j x (U ω) n) := by
  have he : MeasurableSet {p : Ω × ℝ × ℝ | p.2 ∈ active a j x (U p.1) n} := by
    simp only [active,mem_iUnion,ofPred_exists]
    apply MeasurableSet.iUnion
    intro r
    have hm : Measurable (fun ω => clock a j x (U ω) (before r)) :=
      (measurable_cost _ _ _ hu).lintegral_prod_right' (ν:=unitBox.restrict (before r))
    exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const).inter
      ((MeasurableSet.const _).inter (measurableSet_lt (hm.comp measurable_fst) measurable_const))
  have h (ω) : MeasurableSet (active a j x (U ω) n) :=
    (measurable_const (a:=ω) |>.prodMk measurable_id) he
  unfold stopped clock
  simp_rw [← lintegral_indicator (h _)]
  exact ((measurable_cost a j x hu).indicator he).lintegral_prod_right'

theorem stopped_limit {a j x : ℝ} {u : Slice}
    (hf : ∀ r : ℚ, (r:ℝ) < 1 → clock a j x u (before r) ≠ ⊤) :
    (⨆ n, stopped a j x u n) = clock a j x u univ := by
  unfold stopped clock
  rw [← setLIntegral_iUnion_of_directed _ (active_mono a j x u).directed_le]
  suffices he : (⋃ n, active a j x u n) =ᵐ[unitBox] univ by rw [Measure.restrict_congr_set he]
  have hh : ∀ᵐ p ∂unitBox, p.1 < 1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun _ h => h.2
  filter_upwards [hh] with p hp
  obtain ⟨r,hpr,hr⟩ := exists_rat_btwn hp
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (hf r hr)
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop N).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.mpr hr))).exists
  exact iff_of_true (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨r,hpr,by linarith,
    hN.trans_le (by exact_mod_cast hn)⟩⟩) (mem_univ _)

theorem local_finite {a j : ℝ} (ha : 0 < a) (x : ℝ) {u : Slice}
    (h : (∫⁻ p, (u p : ℝ≥0∞)^j ∂unitBox) ≠ ⊤)
    (r : ℚ) (hr : (r:ℝ) < 1) : clock a j x u (before r) ≠ ⊤ := by
  let K := heatKernel (1-r) 0
  have hk : ENNReal.ofReal K ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hk h)
  rw [← lintegral_const_mul' _ _ hk]
  unfold clock
  apply le_trans _ (lintegral_mono' (Measure.restrict_le_self (s:=before r)) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (before r) from
    measurableSet_lt measurable_fst measurable_const)] with p hp
  have ht : p.1 < r := hp
  have hl := sub_pos.mpr (ht.trans hr)
  apply mul_le_mul_left
  apply ENNReal.rpow_le_rpow _ ha.le
  apply ENNReal.ofReal_le_ofReal
  apply (heatKernel_le_at_zero hl _).trans
  simp only [K,heatKernel,ite_eq_left hl,ite_eq_left (sub_pos.mpr hr),ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_div,Real.exp_zero,mul_one]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by have := sub_pos.mpr hr; positivity)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.le _) (by positivity)))
end G17Closed.Weighted
