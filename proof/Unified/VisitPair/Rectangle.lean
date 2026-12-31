import Unified.VisitPair.Scale
import Unified.RenewDensity
import CriticalZoom

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal
namespace Unified.VisitPair

def times := Icc (5/4:ℝ) (3/2)
def centers := Icc (-2:ℝ) 2
def rect := ((volume : Measure ℝ).restrict times).prod (volume.restrict centers)
def bracket (g : ℝ × ℝ → ℝ) := ∫ t in times, ∫ x in centers, g (t,x)
def s₀ (h t : ℝ) := (t-h).toNNReal
def s₁ (h u t : ℝ) := s₀ h t + u.toNNReal

instance rect_finite : IsFiniteMeasure rect := by unfold rect times centers; infer_instance

theorem rect_area (r : ℝ) : (∫ _ : ℝ × ℝ, r ∂rect) = r := by
  unfold rect times centers
  rw [integral_prod _ (integrable_const _)]
  simp only [setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
  norm_num
  ring

theorem bracket_compare {g j : ℝ × ℝ → ℝ} (ig : Integrable g rect) (ij : Integrable j rect)
    {c b : ℝ} (h : ∀ t ∈ times, ∀ x ∈ centers, c*g (t,x) - b ≤ j (t,x)) :
    c*bracket g - b ≤ bracket j := by
  have ht : ∀ᵐ p ∂rect, p.1 ∈ times := Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (show MeasurableSet times from measurableSet_Icc))
  have hx : ∀ᵐ p ∂rect, p.2 ∈ centers := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (show MeasurableSet centers from measurableSet_Icc))
  have le : (∫ p, c*g p - b ∂rect) ≤ ∫ p, j p ∂rect :=
    integral_mono_ae ((ig.const_mul c).sub (integrable_const b)) ij
      ((ht.and hx).mono fun p hp => h p.1 hp.1 p.2 hp.2)
  rw [integral_sub (ig.const_mul c) (integrable_const b),integral_const_mul,rect_area] at le
  unfold rect at ig ij le
  rw [integral_prod _ ig, integral_prod _ ij] at le
  exact le

theorem moving_site {u : ℝ} (hu : 0 < u) :
    Measurable (fun p : State × ℝ => mass (site u p.2) p.1) := by
  have h : Measurable (fun p : State × ℝ =>
      weight u 0 * mass unit (Local18.Focus.focus u 0 p.2 p.1)) :=
    ((meas_mass unit_meas).comp (CriticalGeometry.zoomJoint u 0)).const_mul _
  have eq : (fun p : State × ℝ => mass (site u p.2) p.1) =
      fun p => weight u 0 * mass unit (Local18.Focus.focus u 0 p.2 p.1) := by
    funext p
    rw [focus_ball hu, mul_div_cancel₀ _ (weight_pos hu 0).ne']
  exact eq.symm ▸ h

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω}
    {z h u k H C₂ C c e : ℝ}

def sample (P : Measure Ω) (X Y : Paths.Process Ω) (z u : ℝ)
    (τ : ℝ → ℝ≥0) (S : Set (ℝ × State)) (p : ℝ × ℝ) :=
  ∫ ω in {ω | (p.2,Y (τ p.1) ω) ∈ S}, piB X Y (τ p.1) (site u p.2) ω ∂Q P X Y z

theorem sample_meas (p : Pair P F X Y z) (hz : 0 < z) (hu : 0 < u)
    {τ : ℝ → ℝ≥0} (mt : Measurable τ) {S : Set (ℝ × State)} (ms : MeasurableSet S) :
    Measurable (sample P X Y z u τ S) := by
  let _ := p.prob hz
  have ac : Q P X Y z ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨U,mu,eu⟩ := Shift.path_version (fun t => (p.ax t).mono (F.le t) le_rfl) p.cx
  obtain ⟨V,mv,ev⟩ := Shift.path_version (fun t => (p.ay t).mono (F.le t) le_rfl) p.cy
  let a (r : (ℝ × ℝ) × Ω) := U (τ r.1.1) r.2
  let b (r : (ℝ × ℝ) × Ω) := V (τ r.1.1) r.2
  have ma : Measurable a :=
    mu.comp ((mt.comp measurable_fst.fst).prodMk measurable_snd)
  have mb : Measurable b :=
    mv.comp ((mt.comp measurable_fst.fst).prodMk measurable_snd)
  let D := {r : (ℝ × ℝ) × Ω | (r.1.2,b r) ∈ S}
  let φ (r : (ℝ × ℝ) × Ω) := piB U V (τ r.1.1) (site u r.1.2) r.2
  have md : MeasurableSet D := ms.preimage (measurable_fst.snd.prodMk mb)
  have mn := meas_mass MeasurableSet.univ
  have mp : Measurable φ :=
    (((moving_site hu).comp (ma.prodMk measurable_fst.snd)).sub
      ((moving_site hu).comp (mb.prodMk measurable_fst.snd))).div
      ((mn.comp ma).sub (mn.comp mb))
  have mj := (mp.indicator md).stronglyMeasurable.integral_prod_right' (ν:=Q P X Y z)
  have eq : sample P X Y z u τ S =
      fun q => ∫ ω, D.indicator φ (q,ω) ∂Q P X Y z := by
    funext q
    have mg : MeasurableSet {ω | (q.2,Y (τ q.1) ω) ∈ S} :=
      ms.preimage (measurable_const.prodMk ((p.ay _).mono (F.le _) le_rfl))
    rw [sample,← integral_indicator mg]
    apply integral_congr_ae
    filter_upwards [ac.ae_le eu, ac.ae_le ev] with ω h₁ h₂
    by_cases g : (q.2,V (τ q.1) ω) ∈ S <;>
      simp [D,φ,b,piB,Z,M,h₁,h₂,g]
  rw [eq]
  exact mj.measurable

theorem sample_int (p : Pair P F X Y z) (hz : 0 < z) (hu : 0 < u)
    {τ : ℝ → ℝ≥0} (mt : Measurable τ) {S : Set (ℝ × State)} (ms : MeasurableSet S) :
    Integrable (sample P X Y z u τ S) rect := by
  let _ := p.prob hz
  have ac : Q P X Y z ≪ P := withDensity_absolutelyContinuous _ _
  refine (integrable_const (1:ℝ)).mono' (sample_meas p hz hu mt ms).aestronglyMeasurable ?_
  filter_upwards with q
  let G := {ω | (q.2,Y (τ q.1) ω) ∈ S}
  let B := site u q.2
  let s := τ q.1
  have hb : ∀ᵐ ω ∂(Q P X Y z).restrict G, 0 ≤ piB X Y s B ω ∧ piB X Y s B ω ≤ 1 := by
    filter_upwards [ae_restrict_of_ae (ac.ae_le p.ord)] with ω ho
    have hω : 0 ≤ Z X Y s B ω ∧ Z X Y s B ω ≤ M X Y s ω := diff_bounds (ho s) B
    have hn := hω.1.trans hω.2
    refine ⟨div_nonneg hω.1 hn,?_⟩
    rcases hn.eq_or_lt with h|h
    · simp [piB,← h]
    exact (div_le_one h).mpr hω.2
  have hn := hb.mono fun _ h => h.1
  change ‖∫ ω in G, piB X Y s B ω ∂Q P X Y z‖ ≤ 1
  rw [Real.norm_of_nonneg (integral_nonneg_of_ae hn)]
  refine (integral_mono_of_nonneg hn (integrable_const (1:ℝ))
    (hb.mono fun _ h => h.2)).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact (measureReal_mono (subset_univ G)).trans_eq probReal_univ

theorem sample_times (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1) {t : ℝ} (ht : t ∈ times) :
    s₀ h t ≤ 2 ∧ s₁ h u t ≤ 2 := by
  have h₂ : s₁ h u t ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    have h₁ : 0 ≤ t-h := by linarith [ht.1]
    rw [s₁,s₀,NNReal.coe_add,Real.coe_toNNReal _ h₁,Real.coe_toNNReal _ hu.le]
    norm_num
    linarith [ht.2]
  exact ⟨(show s₀ h t ≤ s₁ h u t from le_self_add).trans h₂,h₂⟩

def fromGrid (P : Measure Ω) (X Y : Paths.Process Ω) (z h u k H C₂ : ℝ) (p : ℝ × ℝ) :=
  initialValue P X Y z (s₀ h p.1) u k p.2 H C₂
def toGrid (P : Measure Ω) (X Y : Paths.Process Ω) (z h u k H C c : ℝ) (p : ℝ × ℝ) :=
  finalValue P X Y z (s₁ h u p.1) u k p.2 H C c

theorem biased_grid {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]
    {N : ℝ → Ω → D} {f : State × D → State}
    (p : Pair P F X Y z) (hz : 0 < z) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1)
    (hH : 0 < H) (hc : 0 < c) (he : 0 ≤ e)
    (cuts : ∀ t ∈ times, Cut P ρ X Y (s₀ h t) (s₁ h u t) (N t) f)
    (ordinary : ∀ x ∈ centers, UnitFirst ρ f u k x H C₂ C c e) :
    c*bracket (fromGrid P X Y z h u k H C₂) - gridLoss P X Y z u k c e ≤
      bracket (toGrid P X Y z h u k H C c) := by
  let A := {p : ℝ × State | p.2 ∈ background u k p.1 H C₂}
  let E := {p : ℝ × State | heat (H*u) p.1 p.2 ≤ C*u^k ∧
    c/2*weight u k ≤ mass (site u p.1) p.2}
  have mh (l : ℝ) : Measurable (fun p : ℝ × State => heat l p.1 p.2) :=
    Absorption.joint_heat.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have ma : MeasurableSet A := measurableSet_le (mh _) measurable_const
  have me : MeasurableSet E :=
    (measurableSet_le (mh _) measurable_const).inter
      (measurableSet_le measurable_const ((moving_site hu).comp measurable_swap))
  have m₀ : Measurable (s₀ h) := by unfold s₀; fun_prop
  have m₁ : Measurable (s₁ h u) := m₀.add measurable_const
  refine bracket_compare (sample_int p hz hu m₀ ma) (sample_int p hz hu m₁ me) ?_
  intro t ht x hx
  obtain ⟨h₀,h₁⟩ := sample_times hu uh hh ht
  exact grid_point p (cuts t ht) h₀ h₁ hz hu hH hc he (ordinary x hx)

end Unified.VisitPair
