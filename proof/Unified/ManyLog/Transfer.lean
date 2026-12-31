import Unified.ManyLog.Scale

/-! Second ordinary observation under the mass bias. The remaining
restart obligation is an equality of ordinary conditional laws. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open G23.Sampling Unified.Local17.Physical
universe u₁

/-- Measurability/integrability needed to integrate a pointwise estimate. -/
def SlabInt (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (5/4:ℝ) (3/2), IntegrableOn (f t) (Icc (-2:ℝ) 2) volume) ∧
    IntegrableOn (fun t => ∫ x in Icc (-2:ℝ) 2, f t x) (Icc (5/4:ℝ) (3/2)) volume

theorem slab_bound {f g : ℝ → ℝ → ℝ} {b e : ℝ}
    (hf : SlabInt f) (hg : SlabInt g)
    (h : ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ x ∈ Icc (-2:ℝ) 2, b * f t x - e ≤ g t x) :
    b * Windows.slab f - e ≤ Windows.slab g := by
  have inner (t : ℝ) (ht : t ∈ Icc (5/4:ℝ) (3/2)) :
      b * (∫ x in Icc (-2:ℝ) 2, f t x) - 4*e ≤ ∫ x in Icc (-2:ℝ) 2, g t x := by
    have h₁ : Integrable (fun x => b*f t x) (volume.restrict (Icc (-2:ℝ) 2)) :=
      (hf.1 t ht).const_mul b
    have h₂ : Integrable (fun _ : ℝ => e) (volume.restrict (Icc (-2:ℝ) 2)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hi := setIntegral_mono_on (h₁.sub h₂) (hg.1 t ht) measurableSet_Icc (h t ht)
    simp only [Pi.sub_apply] at hi
    rw [integral_sub h₁ h₂, integral_const_mul,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)] at hi
    linarith
  have h₁ : Integrable (fun t => b*(∫ x in Icc (-2:ℝ) 2, f t x))
      (volume.restrict (Icc (5/4:ℝ) (3/2))) := hf.2.const_mul b
  have h₂ : Integrable (fun _ : ℝ => 4*e) (volume.restrict (Icc (5/4:ℝ) (3/2))) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hi := setIntegral_mono_on (h₁.sub h₂) hg.2 measurableSet_Icc inner
  simp only [Pi.sub_apply] at hi
  rw [integral_sub h₁ h₂, integral_const_mul,setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num)] at hi
  unfold Windows.slab
  linarith

theorem below_of_tolerance {f g : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n - ε ≤ g n) : Below f g := by
  refine ⟨fun n => max 0 (f n - g n),tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · exact fun _ ht => Eventually.of_forall fun _ => ht.trans_le (le_max_left _ _)
  · intro ε he
    filter_upwards [h (ε/2) (half_pos he)] with n hn
    exact max_lt he (by linarith)
  · exact Eventually.of_forall fun n => by linarith [le_max_right 0 (f n-g n)]

namespace Windows
variable {α γ : ℝ} (w : Windows) (d : Data α γ) (p : Pair.{u₁} α γ)
def cutStart (i : ℕ) (t x : ℝ) (ω : p.Ω) :=
  (p.gap (w.s₁ i t) ω).restrict (Ioo (x-w.r i) (x+w.r i))

def part (i l : ℕ) (t x : ℝ) (sub : p.Ω → FiniteMeasure ℝ) :=
  (w.keep p i t x ∩ w.G d p i l t x).indicator
    (fun ω => ball (sub ω) x (w.R*w.r i/4))

def observed (i : ℕ) (t x : ℝ) (o : p.Ω → Ordinary.{u₁} α γ) (v q : ℝ) :=
  (w.keep p i t x).indicator (fun ω => (o ω).secondObs w v q)

/-- Pointwise ordinary restart. The new pair starts from the lower measure
and exactly the old increment restricted to B(x,r), in u-units. The field
sub is the unscaled intermediate difference at the observation time.
The identity is ordinary (no Q, no lower bound and no little-o here). -/
structure Restart (i l : ℕ) (t x : ℝ) where
  o : p.Ω → Ordinary.{u₁} α γ
  sub : p.Ω → FiniteMeasure ℝ
  start : ∀ᵐ ω ∂p.P, ω ∈ w.keep p i t x →
    (o ω).base = focus (w.u i) (powerIndex α γ) x (p.lowerAt (w.s₁ i t) ω) ∧
    (o ω).inc = focus (w.u i) (powerIndex α γ) x (w.cutStart p i t x ω) ∧
    (o ω).realizes (p.coef.ξ / (w.u i)^powerIndex α γ) (zoom (w.u i) x p.coef.A)
  domination : ∀ᵐ ω ∂p.P, ω ∈ w.keep p i t x →
    (sub ω).toMeasure ≤ (p.gap (w.time d i l t) ω).toMeasure
  read_int : Integrable (w.observed p i t x o (w.dur d i l) (w.ht d i)) p.P
  part_int : Integrable (w.part d p i l t x sub) p.P
  kernel : (∫ ω, w.observed p i t x o (w.dur d i l) (w.ht d i) ω ∂p.P) =
    (∫ ω, w.part d p i l t x sub ω ∂p.P) / w.massUnit α γ i

theorem eligible (i l : ℕ) (t x : ℝ) (k : w.Restart d p i l t x) :
    ∀ᵐ ω ∂p.P, ω ∈ w.keep p i t x →
      (k.o ω).realizes (p.coef.ξ / (w.u i)^powerIndex α γ) (zoom (w.u i) x p.coef.A) ∧
      (k.o ω).secondStart w ∧
      ((k.o ω).inc.mass:ℝ) = p.raw (w.s₁ i t) x (w.r i) ω / w.massUnit α γ i := by
  filter_upwards [k.start,p.raw_bounds d.admissible (w.s₁ i t) x (w.r i)] with ω h hr
  intro hω
  obtain ⟨hb,hi,hm⟩ := h hω
  have he := focus_cut (p.gap (w.s₁ i t) ω) (w.u_pos i) (powerIndex α γ) x
  have hmass : ((k.o ω).inc.mass:ℝ) = p.raw (w.s₁ i t) x (w.r i) ω / w.massUnit α γ i := by
    rw [hi]
    exact he.2
  refine ⟨hm,⟨⟨?_,?_⟩,?_⟩,hmass⟩
  · rw [hi]
    exact he.1
  · rw [hmass]
    exact (div_le_one (w.mass_pos α γ i)).mpr (hr.2.trans hω.2)
  · rw [hb,focus_heat _ (w.u_pos i) (by linarith [w.H_large])]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (w.u_pos i) _)).mpr hω.1.1

def largeMass (i : ℕ) :=
  p.Q.real {ω | ∃ s ≤ (2:ℝ≥0), w.massUnit α γ i < p.M s ω}

def coeff (i : ℕ) := w.second * w.η d i * w.weight α γ i

theorem coeff_pos (i : ℕ) : 0 < w.coeff d i :=
  mul_pos (mul_pos w.second_pos (w.eta_positive d i)) (w.weight_pos α γ i)

theorem terminal (i l : ℕ) (t x : ℝ)
    (hle : (w.s₁ i t).toNNReal ≤ (w.time d i l t).toNNReal)
    (ht : (w.time d i l t).toNNReal ≤ 2) (k : w.Restart d p i l t x) :
    (w.massUnit α γ i / p.m) *
        (∫ ω, w.observed p i t x k.o (w.dur d i l) (w.ht d i) ω ∂p.P) ≤
      ∫ ω, w.S d p i l t x ω ∂p.Q := by
  have hm := w.hit_meas d p i l t x hle
  unfold S
  rw [p.project d.admissible _ _ _ ht hm,k.kernel]
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (w.mass_pos α γ i).ne']
  apply div_le_div_of_nonneg_right _ p.m_pos.le
  apply integral_mono_ae k.part_int
    ((p.raw_int d.admissible _ _ _).indicator (p.F.le _ _ hm))
  filter_upwards [k.domination] with ω hw
  unfold part
  by_cases h : ω ∈ w.keep p i t x ∩ w.G d p i l t x
  · have h' : ω ∈ w.E p i t x ∩ w.G d p i l t x := ⟨h.1.1,h.2⟩
    rw [indicator_of_mem h,indicator_of_mem h']
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hw h.1 _)
  rw [indicator_of_notMem h]
  by_cases he : ω ∈ w.E p i t x ∩ w.G d p i l t x
  · rw [indicator_of_mem he]
    exact measureReal_nonneg
  simp only [indicator_of_notMem he,le_refl]

theorem point_transfer (i l : ℕ) (hl : l < w.J d i)
    {t x : ℝ} (ht : t ∈ Icc (5/4:ℝ) (3/2))
    (k : w.Restart d p i l t x) {ε : ℝ} (hε : 0 < ε)
    (err : ∀ o : Ordinary.{u₁} α γ,
      o.realizes (p.coef.ξ / (w.u i)^powerIndex α γ) (zoom (w.u i) x p.coef.A) →
      o.secondStart w →
      w.massUnit α γ i * (o.secondErr w (w.dur d i l) (w.ht d i) / p.m) ≤ ε) :
    w.coeff d i * (∫ ω, w.firstAt p i t x ω ∂p.Q) -
      (w.coeff d i * w.largeMass p i + ε) ≤ ∫ ω, w.S d p i l t x ω ∂p.Q := by
  obtain ⟨_,_,hsv,hvt,ht2⟩ := w.ordered_times d i l hl ht
  have hv : (w.time d i l t).toNNReal ≤ 2 := Real.toNNReal_le_iff_le_coe.mpr
    (by simpa using hvt.trans ht2)
  have hs := Real.toNNReal_mono hsv.le
  have he := w.E_meas p i t x
  have hk := w.keep_meas p i t x
  have loss := p.discard d.admissible (w.s₁ i t) x (w.r i) (w.massUnit α γ i)
    (hs.trans hv) he
  erw [p.project d.admissible _ x (w.r i) (hs.trans hv) hk] at loss
  let U := w.massUnit α γ i
  let B := w.keep p i t x
  let f := B.indicator (p.raw (w.s₁ i t) x (w.r i))
  let g := w.observed p i t x k.o (w.dur d i l) (w.ht d i)
  have hu : 0 < U := w.mass_pos α γ i
  have hm := p.m_pos
  have hb := w.coeff_pos d i
  have h₁ : Integrable (fun ω => w.coeff d i * (f ω / p.m)) p.P :=
    (((p.raw_int d.admissible _ _ _).indicator (p.F.le _ _ hk)).div_const _).const_mul _
  have h₂ : Integrable (fun _ => ε) p.P := integrable_const _
  have h₃ : Integrable (fun ω => U / p.m * g ω) p.P := k.read_int.const_mul _
  have obs : (∫ ω, w.coeff d i * (f ω / p.m) - ε ∂p.P) ≤
      ∫ ω, U / p.m * g ω ∂p.P := by
    apply integral_mono_ae (h₁.sub h₂) h₃
    filter_upwards [w.eligible d p i l t x k] with ω home
    by_cases hω : ω ∈ w.keep p i t x
    · obtain ⟨matchStart,ad,z⟩ := home hω
      have herror := err (k.o ω) matchStart ad
      have hlow := (k.o ω).second_le w (w.dur d i l) (w.ht d i)
      change w.coeff d i * (f ω / p.m) - ε ≤ U / p.m * g ω
      unfold f B g observed
      rw [indicator_of_mem hω,indicator_of_mem hω]
      refine (sub_le_sub_left herror _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (div_pos hu hm).le)
      rw [z]
      unfold coeff weight Windows.ht U
      have hunit := w.mass_pos α γ i
      apply le_of_eq
      field_simp
    · change w.coeff d i * (f ω / p.m) - ε ≤ U / p.m * g ω
      simp [f,B,g,observed,hω,hε.le]
  rw [integral_sub h₁ h₂,integral_const_mul,integral_div,integral_const,
    probReal_univ,one_smul,integral_const_mul] at obs
  have fin := w.terminal d p i l t x hs hv k
  change (∫ ω, w.firstAt p i t x ω ∂p.Q) ≤
    (∫ ω, f ω ∂p.P) / p.m + w.largeMass p i at loss
  have tail := obs.trans fin
  linarith only [tail,mul_le_mul_of_nonneg_left loss hb.le]
end Windows
end Unified.ManyLog
