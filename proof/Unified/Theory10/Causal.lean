import Unified.Theory10.Heat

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

def past (t : ℝ≥0) (x : Space) : Space :=
  restrictL2 (show MeasurableSet (Prod.fst ⁻¹' Iic (t:ℝ) : Set (ℝ × ℝ)) from
    measurable_fst measurableSet_Iic) x

theorem past_ae (t : ℝ≥0) (x : Space) :
    ⇑(past t x) =ᵐ[volume] (Prod.fst ⁻¹' Iic (t:ℝ)).indicator x :=
  restrictL2_ae (measurable_fst measurableSet_Iic) _

theorem past_inner (t : ℝ≥0) (x y : Space) : ⟪past t x,y⟫ = ⟪x,past t y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [past_ae t x,past_ae t y] with p hx hy
  rw [hx,hy]
  by_cases hp : p ∈ (Prod.fst ⁻¹' Iic (t:ℝ) : Set (ℝ × ℝ))
  · rw [indicator_of_mem hp,indicator_of_mem hp]
  rw [indicator_of_notMem hp,indicator_of_notMem hp,inner_zero_left,inner_zero_right]

omit m in
theorem past_drive (A : Heat) (x : Space) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (S t s : ℝ≥0) (ω : Ω) (y : ℝ) (he : t < s) :
    ⟪past t x,drive A S c u s ω y⟫ = 0 := by
  have heq : past t (A.atom S s y) = 0 := by
    apply Lp.ext
    filter_upwards [past_ae t (A.atom S s y),A.late (S := S) y he,
      Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with p hp hk hz
    rw [hp,hz,Pi.zero_apply]
    by_cases hh : p ∈ (Prod.fst ⁻¹' Iic (t:ℝ) : Set (ℝ × ℝ))
    · rw [indicator_of_mem hh,hk hh]
    exact indicator_of_notMem hh _
  rw [drive,ite_eq_left (lt_of_le_of_lt (show 0 ≤ t from bot_le) he),real_inner_smul_right,past_inner,heq,inner_zero_right,mul_zero]

variable {X Y Z : ℝ≥0 → Ω → Space}

omit [IsProbabilityMeasure P] in
theorem fixed_past (t : ℝ≥0)
    (h : ∀ x : Space, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      ⟪past t x,X S ω⟫ - ⟪past t x,Y S ω⟫ = ⟪past t x,Z S ω⟫) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      p.1 ≤ (t:ℝ) → X S ω p - Y S ω p = Z S ω p := by
  filter_upwards [ae_all_iff.mpr (fun i => h (Conv.basis i))] with ω hw
  intro ht
  have he : past t (X S ω - Y S ω - Z S ω) = 0 := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner,
      inner_sub_right,inner_sub_right,hw i ht,sub_self,inner_zero_right]
  have hp := past_ae t (X S ω - Y S ω - Z S ω)
  rw [he] at hp
  filter_upwards [hp,Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ)),
    Lp.coeFn_sub (X S ω - Y S ω) (Z S ω),Lp.coeFn_sub (X S ω) (Y S ω)] with p h1 h2 h3 h4
  intro hpt
  rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' Iic (t:ℝ) from hpt),h2,Pi.zero_apply,h3,
    Pi.sub_apply,h4,Pi.sub_apply] at h1
  exact sub_eq_zero.mp h1.symm

omit [IsProbabilityMeasure P] in
theorem past_strip
    (h : ∀ t : ℝ≥0, t ≤ S → ∀ x : Space, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      ⟪past t x,X S ω⟫ - ⟪past t x,Y S ω⟫ = ⟪past t x,Z S ω⟫) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      X S ω p - Y S ω p = Z S ω p := by
  obtain ⟨C,hs,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hh := (ae_ball_iff (μ := P) (hs.mono (inter_subset_left (s := C) (t := Iic S)))).mpr
    (fun t ht => fixed_past t (h t ht.2))
  filter_upwards [hh] with ω hw
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp
    (show min (τ ω) (S : WithTop ℝ≥0) ≠ ⊤ from
      (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne)
  have hrs := WithTop.coe_le_coe.mp (hr.le.trans (min_le_right ..))
  have hall : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ t ∈ C ∩ Iic r, p.1 ≤ (t:ℝ) →
      X S ω p - Y S ω p = Z S ω p :=
    (ae_ball_iff (hs.mono inter_subset_left)).mpr fun t ht =>
      hw t ⟨ht.1,le_trans ht.2 hrs⟩ ((WithTop.coe_le_coe.mpr ht.2).trans (hr.le.trans (min_le_left ..)))
  have hn : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ (r:ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s : ℝ ∂volume, s ≠ (r:ℝ) by simp [ae_iff])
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

end Unified.Theory10
