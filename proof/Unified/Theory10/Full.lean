import Unified.Theory10.Insertion

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}

def Full (A : Heat) (T : ℝ≥0) (U : Set ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  PredictableField F u ∧ Square P T univ u ∧
  ∀ S ≤ T, ∃ X, Jump Conv.basis D (drive A S c u) 0 S (bandSet U (Ioi 0)) X ∧
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, slice u ω p = G ω p + X S ω p

include hu hb hm hc in
theorem compare_full {Y : ℝ≥0 → Ω → Space}
    (hx : Capped D A T U M c u G) (hp : PredictableField F v) (hf : Square P T univ v)
    (hy : Jump Conv.basis D (drive A T c v) 0 T (bandSet U (Ioi 0)) Y)
    (he : ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm), ∀ᵐ p ∂Clock.spaceTime T,
      slice u ω p = G ω p + Y T ω p := by
  have h1 := drive_pred A hc hx.1 T
  have h2 := drive_pred A hc hp T
  have hf1 := drive_mem hu A hc hx.1 hx.2.1 le_rfl
  have hf2 := drive_mem hu A hc hp hf le_rfl
  have hs := drive_supp A hc T v
  obtain ⟨K,hk⟩ := jump_exists Conv.basis D h2
    (show MeasurableSet (bandSet U (Ioc 0 M)) from measurable_snd (hu.prod measurableSet_Ioc))
    (jump_clock hu hb a hs hf2)
  obtain ⟨X,hX,hh⟩ := hx.2.2 T le_rfl
  have hl : box T U ≤ box T univ := Measure.restrict_mono_set _
    (show Ioc 0 T ×ˢ U ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1,trivial⟩)
  have hw := hilbert_terminal D hu hb hm Conv.basis le_rfl h1 h2 hf1 hf2 hX hk
    (A := fun _ => (0 : Space))
    (X := fun ω => X T ω - vectorDrift a T U M (drive A T c u) ω)
    (Y := fun ω => K T ω - vectorDrift a T U M (drive A T c v) ω)
    (ae_of_all _ fun _ => by rw [zero_add]) (ae_of_all _ fun _ => by rw [zero_add])
    (by
      filter_upwards [he] with ω hw
      filter_upwards [(Measure.absolutelyContinuous_of_le hl).ae_le hw] with p hq
      simp only [vecTest,drive,hq])
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  have hcorr := vector_corrected D hu hb hm Conv.basis h2 hf2 hk hy
  filter_upwards [hw,hac.ae_le hh,hac.ae_le hcorr,cap_absent D hu hb hm (le_refl T) le_rfl]
    with ω hxy hv heq hn
  have hz : X T ω - vectorDrift a T U M (drive A T c u) ω = Y T ω :=
    hxy.trans (heq T le_rfl hn).symm
  rw [← hz]
  exact hv

variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

include hu hb hc in
theorem patch_at (h : ∀ i : ℕ, Capped D A T U (i + 1 : ℝ) c (H i) G) :
    ∀ᵐ ω ∂P, ∀ S ≤ T, ∀ i, (S : WithTop ℝ≥0) ≤ capTime D hu hb i ω →
      ∀ᵐ p ∂box S univ, H i p.1 ω p.2 = patch (capTime D hu hb) H p.1 ω p.2 := by
  filter_upwards [(cap_patch D hu hb A hc h).2] with ω hw
  intro S hS i hi
  filter_upwards [(Measure.absolutelyContinuous_of_le (box_mono hS univ)).ae_le hw,
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp ht
  exact (hp i ((WithTop.coe_le_coe.mpr ht.1.2).trans hi)).symm

include hu hb hc in
theorem patch_square (h : ∀ i : ℕ, Capped D A T U (i + 1 : ℝ) c (H i) G) :
    Square P T univ (patch (capTime D hu hb) H) := by
  filter_upwards [cover_time D hu hb T,patch_at D hu hb A hc h,
    ae_all_iff.mpr (fun i => (h i).2.1)] with ω hw he hs
  obtain ⟨i,hi⟩ := hw.exists
  exact (hs i).ae_eq (he T le_rfl i hi.le)

include hu hb hc in
theorem patch_full (h : ∀ i : ℕ, Capped D A T U (i + 1 : ℝ) c (H i) G) :
    Full D A T U c (patch (capTime D hu hb) H) G := by
  let w := patch (capTime D hu hb) H
  have hp := (cap_patch D hu hb A hc h).1
  have hf := patch_square D hu hb A hc h
  refine ⟨hp,hf,?_⟩
  intro S hS
  have hf' : Square P S univ w := hf.mono fun _ hw => hw.mono_measure (box_mono hS _)
  obtain ⟨Y,hY⟩ := jump_exists Conv.basis D (drive_pred A hc hp S)
    (show MeasurableSet (bandSet U (Ioi 0)) from measurable_snd (hu.prod measurableSet_Ioi))
    (jump_clock hu hb a (drive_supp A hc S w) (drive_mem hu A hc hp hf hS))
  refine ⟨Y,hY,?_⟩
  have aux (i : ℕ) : ∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < capTime D hu hb i ω →
      ∀ᵐ p ∂Clock.spaceTime S, slice w ω p = G ω p + Y S ω p := by
    have hm : 0 < (i:ℝ) + 1 := by positivity
    let B := upperBand a S hu hb hm
    have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
    have hn : ∀ᵐ ω ∂capMeasure D B, (S : WithTop ℝ≥0) < capTime D hu hb i ω := by
      filter_upwards [hac.ae_le (before_first D hu hb hm S),cap_absent D hu hb hm
        (le_refl S) le_rfl] with ω hw he using hw.mpr he
    have eh : ∀ᵐ ω ∂capMeasure D B, ∀ᵐ p ∂box S univ, H i p.1 ω p.2 = w p.1 ω p.2 := by
      filter_upwards [hn,hac.ae_le (patch_at D hu hb A hc h)] with ω hw he using he S hS i hw.le
    have hu' := compare_full D hu hb hm A hc (restrict_cap D A (h i) hS) hp hf' hY eh
    have back : P.restrict (absent D B) ≪ capMeasure D B :=
      Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
    filter_upwards [(ae_restrict_iff' (absent_meas D B)).mp (back.ae_le hu'),
      (ae_restrict_iff' (absent_meas D B)).mp (back.ae_le eh)] with ω h1 h2
    intro ht
    have hω := no_mark_of_lt D hu hb hm ht
    have he : power S univ (H i - w) ω = 0 := by
      unfold power
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h2 hω] with p he
      simp [vecTest,he]
    have hn' : eLpNorm (slice (H i - w) ω) 2 (Clock.spaceTime S) = 0 := by
      have hd := sub_pred (h i).1 hp
      rw [norm_energy hd,← power_eq hd,he,ENNReal.zero_rpow_of_pos (by norm_num)]
    filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp hn',h1 hω]
      with p h0 h'
    simp only [slice,Pi.sub_apply,Pi.zero_apply,sub_eq_zero] at h0
    exact h0.symm.trans h'
  filter_upwards [cover_time D hu hb S,ae_all_iff.mpr aux] with ω hw he
  obtain ⟨i,hi⟩ := hw.exists
  exact he i hi

end Unified.Theory10
#print axioms Unified.Theory10.patch_full
