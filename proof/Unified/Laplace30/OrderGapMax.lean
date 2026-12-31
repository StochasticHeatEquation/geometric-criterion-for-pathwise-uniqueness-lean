import MarkedFlux

/-! Finite-coordinate parabolic maximum principle with integral
subsolutions. A coordinate may jump down. No continuity or
differentiability of the expected coordinates is required. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder.Gap
open Theory11 (clock clock_Ioc)
open Theory12.DC30 (sliceClock)
set_option maxHeartbeats 450000

variable {ι : Type*} {d : ℝ≥0 → ι → ℝ} {f : ι → ℝ≥0 → ℝ}
    {rate : ℝ}

structure Subsolution (d : ℝ≥0 → ι → ℝ) (f : ι → ℝ≥0 → ℝ) (rate : ℝ) : Prop where
  pos : 0 < rate
  bound : ∀ T : ℝ≥0, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ T, ∀ i, |d s i| ≤ B
  inc : ∀ i s t, s ≤ t → Integrable (f i) (sliceClock s t) ∧
    d t i - d s i ≤ ∫ r in Ioc s t, f i r ∂clock
  drift : ∀ s (B : ℝ), 0 ≤ B → (∀ j, d s j ≤ B) → ∀ i, f i s ≤ rate * (B - d s i)

theorem slice_bound (s t : ℝ≥0) (hst : s ≤ t) {g : ℝ≥0 → ℝ}
    (hi : Integrable g (sliceClock s t)) {C : ℝ}
    (hc : ∀ r ∈ Ioc s t, g r ≤ C) :
    (∫ r in Ioc s t, g r ∂clock) ≤ ((t:ℝ)-s)*C := by
  refine (integral_mono_ae hi (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hc r hr)).trans_eq ?_
  change (∫ _r in Ioc s t, C ∂clock) = _
  rw [setIntegral_const,smul_eq_mul,measureReal_def,clock_Ioc hst,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]

theorem Subsolution.half (h : Subsolution d f rate)
    {a b : ℝ≥0} (_hab : a ≤ b) (hδ : ((b:ℝ)-a)*rate ≤ 1/2)
    (ha : ∀ i, d a i ≤ 0) {B : ℝ} (hn : 0 ≤ B)
    (hb : ∀ s ∈ Icc a b, ∀ i, d s i ≤ B) (t : ℝ≥0) (ht : t ∈ Icc a b) (i : ι) :
    d t i ≤ B/2 := by
  let E := (fun r => B - d r i) '' Icc a t
  let C := sSup E
  obtain ⟨R,_,hR⟩ := h.bound b
  have eb : BddAbove E := by
    refine ⟨B+R,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    have lo := (abs_le.mp (hR r (hr.2.trans ht.2) i)).1
    dsimp
    linarith
  have ec (s : ℝ≥0) (hs : s ∈ Icc a t) : B - d s i ≤ C :=
    le_csSup eb ⟨s,hs,rfl⟩
  have hc : B ≤ C := le_trans (show B ≤ B - d a i by linarith only [ha i]) (ec a ⟨le_rfl,ht.1⟩)
  have step (s : ℝ≥0) (hs : s ∈ Icc a t) : d t i - d s i ≤ C/2 := by
    obtain ⟨hi,he⟩ := h.inc i s t hs.2
    have mm (r : ℝ≥0) (hr : r ∈ Ioc s t) : f i r ≤ rate*C := by
      have ar := hs.1.trans hr.1.le
      exact (h.drift r B hn (hb r ⟨ar,hr.2.trans ht.2⟩) i).trans
        (mul_le_mul_of_nonneg_left (ec r ⟨ar,hr.2⟩) h.pos.le)
    refine (he.trans (slice_bound s t hs.2 hi mm)).trans ?_
    have hst : (t:ℝ)-s ≤ (b:ℝ)-a :=
      sub_le_sub (NNReal.coe_le_coe.mpr ht.2) (NNReal.coe_le_coe.mpr hs.1)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hst h.pos.le).trans hδ) (hn.trans hc)).trans_eq (by ring)
  have hh : C ≤ B - d t i + C/2 := by
    refine csSup_le ⟨_,a,⟨le_rfl,ht.1⟩,rfl⟩ ?_
    rintro _ ⟨s,hs,rfl⟩
    dsimp
    linarith only [step s hs]
  linarith only [hc,hh]

theorem Subsolution.slab (h : Subsolution d f rate)
    {a b : ℝ≥0} (hab : a ≤ b) (hδ : ((b:ℝ)-a)*rate ≤ 1/2)
    (ha : ∀ i, d a i ≤ 0) :
    ∀ t ∈ Icc a b, ∀ i, d t i ≤ 0 := by
  let E := insert (0:ℝ) {x | ∃ (s : ℝ≥0), s ∈ Icc a b ∧ ∃ i, x = d s i}
  obtain ⟨R,h0,hR⟩ := h.bound b
  have eb : BddAbove E := by
    refine ⟨R,?_⟩
    rintro x (rfl|⟨s,hs,i,rfl⟩)
    · exact h0
    · exact (abs_le.mp (hR s hs.2 i)).2
  have ht : 0 ∈ E := mem_insert _ _
  have hn := le_csSup eb ht
  have hb : ∀ s ∈ Icc a b, ∀ i, d s i ≤ sSup E :=
    fun s hs i => le_csSup eb (Or.inr ⟨s,hs,i,rfl⟩)
  have hhalf : sSup E ≤ sSup E / 2 := by
    refine csSup_le ⟨0,ht⟩ ?_
    rintro x (rfl|⟨s,hs,i,rfl⟩)
    · exact div_nonneg hn (by norm_num)
    exact h.half hab hδ ha hn hb s hs i
  exact fun t h' i => (hb t h' i).trans (by linarith only [hhalf])

theorem Subsolution.maximum (h : Subsolution d f rate) (h0 : ∀ i, d 0 i ≤ 0)
    (t : ℝ≥0) (i : ι) : d t i ≤ 0 := by
  let δ : ℝ≥0 := ⟨1/2/rate,div_nonneg (by norm_num) h.pos.le⟩
  have hp : 0 < δ := NNReal.coe_pos.mp (div_pos (by norm_num) h.pos)
  have ind (n : ℕ) : ∀ u ≤ n • δ, ∀ j, d u j ≤ 0 := by
    induction n with
    | zero =>
      intro u hu
      rw [zero_smul] at hu
      rw [le_antisymm hu bot_le]
      exact h0
    | succ n ih =>
      rw [succ_nsmul]
      intro u hu j
      rcases le_total u (n • δ) with hle | hle
      · exact ih u hle j
      have hm : ((↑(n • δ + δ) : ℝ) - ↑(n • δ)) * rate ≤ 1/2 := by
        rw [NNReal.coe_add,add_sub_cancel_left]
        exact (div_mul_cancel₀ _ h.pos.ne').le
      exact h.slab (le_add_of_nonneg_right bot_le) hm (ih _ le_rfl) u ⟨hle,hu⟩ j
  obtain ⟨n,hn⟩ := exists_lt_nsmul hp t
  exact ind n t hn.le i

end Unified.Laplace30.DualOrder.Gap
