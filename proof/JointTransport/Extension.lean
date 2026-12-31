import JointTransport.Controls

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped Topology
namespace Unified.JointTransport.Rigidity
open Theory06.Vague

/-- The same extension on all weighted levels, including locally finite
measures. No strict positivity on infinite-mass measures is assumed. -/
structure Extension (G : Measure ℝ → ℝ) : Prop where
  zero : G 0 = 0
  boxes : ∀ L : ℝ, 0 < L → ∃ a : ℝ, 0 < a ∧ ∀ ν : State, box L ν → a ≤ G ν
  cont : ∀ {s : ℕ → Measure ℝ} {μ : Measure ℝ} {L : ℝ},
    (∀ n, IsLocallyFiniteMeasure (s n)) → IsLocallyFiniteMeasure μ →
    (∀ n, withinY (s n) L) → withinY μ L →
    realVague s μ → Tendsto (fun n => G (s n)) atTop (𝓝 (G μ))

variable {G : Measure ℝ → ℝ} {L γ : ℝ} {g : ℝ → ℝ}

theorem Extension.positive (e : Extension G) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (b : withinY μ L) (nz : μ ≠ 0) : 0 < G μ := by
  let s (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  let ν (n : ℕ) : State := ⟨μ.restrict (s n),⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩⟩
  have level (n : ℕ) : withinY (ν n : Measure ℝ) L :=
    ⟨b.1.mono_measure Measure.restrict_le_self,
      le_trans (integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => heatKernel_nonneg _ _) b.1) b.2⟩
  have lim : realVague (fun n => (ν n : Measure ℝ)) μ := by
    intro f
    obtain ⟨k,hk⟩ := compactBox f
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    change (∫ x, f x ∂μ) = ∫ x in s n, f x ∂μ
    have u : (k:ℝ) ≤ n := by exact_mod_cast hn
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun x hx => hk x fun y => hx ⟨(neg_le_neg u).trans y.1,y.2.trans u⟩
  obtain ⟨d,hd⟩ : ∃ d, ν d ≠ 0 := by
    by_contra! h
    have un : (⋃ n, s n) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
    apply Measure.measure_univ_ne_zero.mpr nz
    rw [← un]
    apply measure_iUnion_null
    intro n
    rw [← Measure.restrict_apply_univ]
    change (ν n : Measure ℝ) univ = 0
    rw [h]
    rfl
  let M := max L (Z (ν d))⁻¹
  have z := z_pos hd
  have mp : 0 < M := (inv_pos.mpr z).trans_le (le_max_right _ _)
  obtain ⟨a,ha,lo⟩ := e.boxes M mp
  have t := e.cont (fun _ => inferInstance) inferInstance level b lim
  apply ha.trans_le
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop d] with n hn
  apply lo
  refine ⟨?_,le_trans (level n).2 (le_max_left _ _)⟩
  have dz : M⁻¹ ≤ Z (ν d) := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr z)
      (le_max_right L (Z (ν d))⁻¹)
  have u : (d:ℝ) ≤ n := by exact_mod_cast hn
  exact dz.trans (integral_mono_measure
    (Measure.restrict_mono (Icc_subset_Icc (neg_le_neg u) u) le_rfl)
    (Eventually.of_forall fun _ => heatKernel_nonneg _ _) (moment_int (ν n) zero_lt_one))

def atLevel (g : ℝ → ℝ) (L : ℝ) := positiveL1loc g ∧ withinY (density g) L

theorem Extension.zero_iff (e : Extension G) (b : atLevel g L) :
    G (density g) = 0 ↔ g =ᵐ[volume] 0 := by
  haveI := density_finite b.1
  have m := b.1.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  constructor
  · intro h
    have eq : density g = 0 := by
      by_contra he
      exact (e.positive b.2 he).ne' h
    filter_upwards [(withDensity_eq_zero_iff m).mp eq,b.1.2] with x hx px
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) px
  · intro h
    have z : density g = 0 := by
      apply (withDensity_eq_zero_iff m).mpr
      filter_upwards [h] with x hx
      simp [hx]
    rw [z,e.zero]

theorem dominated_level (b : atLevel g L) {v : ℝ → ℝ}
    (m : AEMeasurable v volume) (bd : ∀ᵐ x ∂volume, 0 ≤ v x ∧ v x ≤ g x) :
    atLevel v L := by
  have le : density v ≤ density g := withDensity_mono
    (bd.mono fun _ h => ENNReal.ofReal_le_ofReal h.2)
  refine ⟨⟨b.1.1.mono m.aestronglyMeasurable ?_,bd.mono fun _ h => h.1⟩,
    b.2.1.mono_measure le,(integral_mono_measure le
      (Eventually.of_forall fun _ => heatKernel_nonneg _ _) b.2.1).trans b.2.2⟩
  filter_upwards [bd,b.1.2] with x hx px
  rw [Real.norm_of_nonneg hx.1,Real.norm_of_nonneg px]
  exact hx.2

theorem transform_level (p : γ < 1) (b : atLevel g L)
    {f : ℝ → ℝ} (m : AEMeasurable f volume) (q : ∀ᵐ x ∂volume, 0 ≤ f x) :
    atLevel (transform γ f g) L := by
  apply dominated_level b
  · have a := b.1.1.aestronglyMeasurable.aemeasurable
    unfold transform absorb
    exact (((a.pow_const (1-γ)).sub (aemeasurable_const.mul m)).max
      aemeasurable_const).pow_const (1-γ)⁻¹
  · filter_upwards [q,b.1.2] with x hx px
    exact absorb_le (sub_pos.mpr p) (mul_nonneg (sub_nonneg.mpr p.le) hx) px

theorem Extension.transform_tendsto (e : Extension G) (p : γ < 1) (b : atLevel g L)
    {s : ℕ → ℝ → ℝ} (hs : ∀ n, control (s n))
    {f : ℝ → ℝ} (m : AEMeasurable f volume) (q : ∀ᵐ x ∂volume, 0 ≤ f x)
    (lim : ∀ᵐ x ∂volume, Tendsto (fun n => s n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => G (density (transform γ (s n) g))) atTop
      (𝓝 (G (density (transform γ f g)))) := by
  have a (n : ℕ) := transform_level p b (hs n).1.continuous.measurable.aemeasurable
    (ae_of_all _ (hs n).2.2)
  have c := transform_level p b m q
  apply e.cont (fun n => density_finite (a n).1) (density_finite c.1)
    (fun n => (a n).2) c.2
  apply local_vague (fun n => (a n).1) c.1
  intro k
  let B := Icc (-(k:ℝ)) k
  let d := fun n x => |transform γ (s n) g x - transform γ f g x|
  have h : Tendsto (fun n => ∫ x in B, d n x) atTop (𝓝 (∫ _x in B, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro n
      exact ((a n).1.1.aestronglyMeasurable.sub c.1.1.aestronglyMeasurable).norm.restrict
    · exact b.1.1.integrableOn_isCompact isCompact_Icc
    · intro n
      apply ae_restrict_of_ae
      filter_upwards [q,b.1.2] with x hx px
      have u := absorb_le (sub_pos.mpr p)
        (mul_nonneg (sub_nonneg.mpr p.le) ((hs n).2.2 x)) px
      have v := absorb_le (sub_pos.mpr p)
        (mul_nonneg (sub_nonneg.mpr p.le) hx) px
      unfold d transform
      rw [Real.norm_eq_abs,abs_abs]
      exact abs_le.mpr ⟨by linarith [u.1,v.2],by linarith [u.2,v.1]⟩
    · apply ae_restrict_of_ae
      filter_upwards [lim] with x hx
      have z : Tendsto (fun n => transform γ (s n) g x) atTop
          (𝓝 (transform γ f g x)) := by
        unfold transform absorb
        exact ((tendsto_const_nhds.sub (hx.const_mul (1-γ))).max
          tendsto_const_nhds).rpow_const (Or.inr (inv_nonneg.mpr (sub_nonneg.mpr p.le)))
      simpa only [d,sub_self,abs_zero] using
        (z.sub (tendsto_const_nhds (x:=transform γ f g x))).abs
  simpa only [integral_zero] using h

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.Extension.positive
#print axioms Unified.JointTransport.Rigidity.Extension.positive
#check @Unified.JointTransport.Rigidity.Extension.zero_iff
#print axioms Unified.JointTransport.Rigidity.Extension.zero_iff
#check @Unified.JointTransport.Rigidity.dominated_level
#print axioms Unified.JointTransport.Rigidity.dominated_level
#check @Unified.JointTransport.Rigidity.transform_level
#print axioms Unified.JointTransport.Rigidity.transform_level
#check @Unified.JointTransport.Rigidity.Extension.transform_tendsto
#print axioms Unified.JointTransport.Rigidity.Extension.transform_tendsto
