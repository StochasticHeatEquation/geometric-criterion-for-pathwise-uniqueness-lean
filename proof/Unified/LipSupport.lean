import Unified.ConvMild

/-! A scalar read supported in the past determines the space-time field
there. Countable tests allow the time cutoff to depend on the sample. -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Couple.Lip
open Conv

def Earlier (T t : ℝ≥0) (x : Conv.Space) : Prop :=
  ∀ s y, t < s → inner ℝ x (Conv.atom T s y) = 0

private theorem zero_before {T t : ℝ≥0} {z : Conv.Space}
    (h : ∀ x, Earlier T t x → inner ℝ x z = 0) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≤ (t:ℝ) → z p = 0 := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic (t:ℝ)
  have ha : MeasurableSet A := measurableSet_Iic.preimage measurable_fst
  have hm := (Lp.memLp z).indicator ha.nullMeasurableSet
  let x : Conv.Space := hm.toLp _
  have hx : x =ᵐ[volume] A.indicator z := hm.coeFn_toLp
  have hp : Earlier T t x := by
    intro s y hts
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hx, atom_ae T s y] with p hp he
    rw [Pi.zero_apply]
    by_cases hA : p ∈ A
    · have hle : p.1 ≤ (t:ℝ) := hA
      have hn : ¬ ((s:ℝ) < p.1 ∧ p.1 < (T:ℝ)) :=
        fun hh => (not_lt_of_ge (hle.trans (show (t:ℝ) ≤ s from hts.le))) hh.1
      rw [he,ite_eq_right hn,inner_zero_right]
    · rw [hp,indicator_of_notMem hA,inner_zero_left]
  have hi : inner ℝ x x = inner ℝ x z := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with p hp
    by_cases hA : p ∈ A
    · rw [hp,indicator_of_mem hA]
    · rw [hp,indicator_of_notMem hA,inner_zero_left,inner_zero_left]
  have he : x = 0 := inner_self_eq_zero.mp (hi.trans (h x hp))
  rw [he] at hx
  filter_upwards [hx,Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with p hp hz
  intro hpt
  rw [indicator_of_mem (show p ∈ A from hpt)] at hp
  exact hp.symm.trans hz

variable {T t : ℝ≥0} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → WithTop ℝ≥0} {M N L : ℝ≥0 → Ω → Conv.Space}

private theorem fixed_before
    (h : ∀ x : Conv.Space, Earlier T t x → ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      inner ℝ x (M T ω) - inner ℝ x (N T ω) = inner ℝ x (L T ω)) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      p.1 ≤ (t:ℝ) → (M T ω) p - (N T ω) p = (L T ω) p := by
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense {x : Conv.Space // Earlier T t x}
  have hh : ∀ᵐ ω ∂P, ∀ x ∈ S, (t : WithTop ℝ≥0) ≤ τ ω →
      inner ℝ x.val (M T ω) - inner ℝ x.val (N T ω) = inner ℝ x.val (L T ω) :=
    (ae_ball_iff hs).mpr fun x _ => h x.val x.property
  filter_upwards [hh] with ω hw
  intro ht
  let z := M T ω - N T ω - L T ω
  have he : (fun x : {x : Conv.Space // Earlier T t x} => inner ℝ x.val z) =
      (fun _ => (0:ℝ)) := by
    apply Continuous.ext_on hd (continuous_subtypeVal.inner continuous_const) continuous_const
    intro x hx
    simp only [z,inner_sub_right,hw x hx ht,sub_self]
  have hz := zero_before (T:=T) (t:=t) (z:=z) (fun x hx => congrFun he ⟨x,hx⟩)
  filter_upwards [hz,Lp.coeFn_sub (M T ω - N T ω) (L T ω),
    Lp.coeFn_sub (M T ω) (N T ω)] with p hp h₁ h₂
  intro hpt
  have heq := hp hpt
  simp only [z,h₁,h₂,Pi.sub_apply] at heq
  exact sub_eq_zero.mp heq

/-- The sample-dependent endpoint has null time section, so no measurability
or stopping-time hypothesis is required for the cutoff here. -/
theorem before_support
    (h : ∀ t : ℝ≥0, t ≤ T → ∀ x : Conv.Space, Earlier T t x →
      ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
        inner ℝ x (M T ω) - inner ℝ x (N T ω) = inner ℝ x (L T ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      (M T ω) p - (N T ω) p = (L T ω) p := by
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hh : ∀ᵐ ω ∂P, ∀ t ∈ S ∩ Iic T, (t : WithTop ℝ≥0) ≤ τ ω →
      ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≤ (t:ℝ) →
        (M T ω) p - (N T ω) p = (L T ω) p :=
    (ae_ball_iff (hs.mono inter_subset_left)).mpr fun t ht => fixed_before (h t ht.2)
  filter_upwards [hh] with ω hw
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp
    (show min (τ ω) (T : WithTop ℝ≥0) ≠ ⊤ from
      (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne)
  have hrt : r ≤ T := WithTop.coe_le_coe.mp (hr.le.trans (min_le_right ..))
  have hτ : (r : WithTop ℝ≥0) ≤ τ ω := hr.le.trans (min_le_left ..)
  have hall : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ t ∈ S ∩ Iic r, p.1 ≤ (t:ℝ) →
      (M T ω) p - (N T ω) p = (L T ω) p :=
    (ae_ball_iff (hs.mono inter_subset_left)).mpr fun t ht =>
      hw t ⟨ht.1,le_trans ht.2 hrt⟩ ((WithTop.coe_le_coe.mpr ht.2).trans hτ)
  have hn : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ (r:ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s : ℝ ∂volume, s ≠ (r:ℝ) by
      simp [ae_iff])
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_of_ae hall,ae_restrict_of_ae hn,
    ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp hne hmem
  intro hle
  have hpr : p.1.toNNReal ≤ r := by
    rw [← WithTop.coe_le_coe,hr]
    exact le_min hle (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hmem.2))
  obtain ⟨t,ht,hl,hu⟩ := hd.exists_between ((Real.toNNReal_lt_iff_lt_coe hmem.1.le).mpr
    (lt_of_le_of_ne (Real.toNNReal_le_iff_le_coe.mp hpr) hne))
  exact hp t ⟨ht,hu.le⟩ (Real.toNNReal_le_iff_le_coe.mp hl.le)

end Unified.Couple.Lip
