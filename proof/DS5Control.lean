import DS5Value

/-! Truncation and comparison on the same probability space as the PRM.
    The loss term uses the hit of the full box and permits arbitrary
    dependence between that hit and the left-density field. -/
noncomputable section
open MeasureTheory Set Filter Real Unified Unified.Stable Unified.Stable.Laplace
open DS5.Marks DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 1800000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {ε ξ γ q d R : ℝ} {u : Paths.Field Ω}

def factor (a : Index) (ε γ d R : ℝ) := R / (gap a ε * (d^γ/2))
def tailFactor (q R : ℝ) := (R^(q-1))⁻¹
def cutoff (D : MarkedPRM a P F) (ε : ℝ) (ω : Ω) :=
  First.cap (D.N ω) (markBox a ε).carrier (1/2)
def pre (D : MarkedPRM a P F) (ε : ℝ) (v : Ω × Point → ℝ) (ω : Ω) :=
  (before (cutoff D ε ω)).indicator (fun p => v (ω,p))
def comp (D : MarkedPRM a P F) (ε : ℝ) (v : Ω × Point → ℝ) :=
  First.cost D (markBox a ε) (1/2) v

theorem pos_factor (a : Index) (he : 0 < ε) (hd : 0 < d) (hr : 0 < R) (γ : ℝ) :
    0 < factor a ε γ d R :=
  div_pos hr (mul_pos (gap_pos a he) (half_pos (rpow_pos_of_pos hd γ)))

theorem pre_int (D : MarkedPRM a P F) (ε : ℝ) (v : Ω × Point → ℝ) (ω : Ω) :
    (∫ p, pre D ε v ω p ∂law a ε) = comp D ε v ω := by
  rw [pre,law,integral_indicator (before_meas _),Measure.restrict_restrict (before_meas _),
    inter_comm]
  rfl

theorem local_compare (D : MarkedPRM a P F) (he : 0 < ε)
    (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hq : 1 < q)
    (hd : 0 < d) (hr : 0 < R) (hs : ξ^γ ≤ d^γ/2)
    (u : Paths.Field Ω) (ω : Ω) (p : Point) (hp : p ∈ (markBox a ε).carrier) :
    let U := lifted (fld u) (ω,p)
    let v := valAt a ε ξ γ u
    U * lowFlag a ε p.2.2 ≤
      (d + R * flag (hit D ε) ω) + tailFactor q R * U^q +
      factor a ε γ d R * pre D ε v ω p ∧
    pre D ε (fun x => (v x)^q) ω p ≤ ε^q * (1 + U^q) := by
  classical
  let U := lifted (fld u) (ω,p)
  let v := valAt a ε ξ γ u
  let b := gap a ε * (d^γ/2)
  have hu : 0 ≤ U := (u p.1 ω p.2.1).coe_nonneg
  have hq' := zero_lt_one.trans hq
  obtain ⟨hn,hupp⟩ := point_upper he hξ hg hg' hq' u (ω,p) hp
  have hb : 0 < b := mul_pos (gap_pos a he) (half_pos (rpow_pos_of_pos hd γ))
  have hpre : 0 ≤ pre D ε v ω p := by
    by_cases ht : p ∈ before (cutoff D ε ω)
    · rw [pre,indicator_of_mem ht]
      exact hn
    · simp [pre,ht]
  have hrp := mul_nonneg (pos_factor a he hd hr γ).le hpre
  have hf : 0 ≤ R * flag (hit D ε) ω := by
    by_cases h : ω ∈ hit D ε <;> simp [flag,h,hr.le]
  have htail : 0 ≤ tailFactor q R * U^q :=
    mul_nonneg (inv_nonneg.mpr (rpow_nonneg hr.le _)) (rpow_nonneg hu _)
  constructor
  · change U * lowFlag a ε p.2.2 ≤ d + R * flag (hit D ε) ω + tailFactor q R * U^q +
      factor a ε γ d R * pre D ε v ω p
    by_cases hlo : p.2.2 ∈ lower a ε
    · rw [lowFlag,indicator_of_mem hlo,mul_one]
      rcases lt_or_ge U d with ht|ht
      · linarith only [hf,ht,htail,hrp]
      rcases lt_or_ge R U with hl|hl
      · have hd' : U ≤ tailFactor q R * U^q := cut_tail hq hr hl
        linarith only [hd',hd,hf,hrp]
      by_cases hit' : ω ∈ hit D ε
      · rw [flag,indicator_of_mem hit',mul_one]
        linarith only [hl,hd,htail,hrp]
      have empty : D.N ω (markBox a ε).carrier = 0 := Classical.byContradiction (fun h => hit' h)
      have ht' : p ∈ before (cutoff D ε ω) := by
        rw [cutoff,First.cap,if_pos empty]
        exact window_end a ε p hp
      have hfloor : b ≤ pre D ε v ω p := by
        rw [pre,indicator_of_mem ht']
        change b ≤ valAt a ε ξ γ u (ω,p)
        have hlo' : cdf a ε p.2.2 < 1/2 := hlo
        rw [valAt,if_pos hlo',mul_comm]
        exact mul_le_mul (raised_bounds a he hp.2.2 hlo').2.2.1
          (amp_floor hξ hg hd hs ht) (half_pos (rpow_pos_of_pos hd γ)).le
          ((gap_pos a he).le.trans (raised_bounds a he hp.2.2 hlo').2.2.1)
      have hd' : R ≤ factor a ε γ d R * pre D ε v ω p := by
        have hk := mul_le_mul_of_nonneg_left hfloor (pos_factor a he hd hr γ).le
        exact (show factor a ε γ d R * b = R from div_mul_cancel₀ _ hb.ne').symm.trans_le hk
      linarith only [hl,hd',hd,hf,htail]
    · rw [lowFlag,indicator_of_notMem hlo,mul_zero]
      linarith only [hd,hf,htail,hrp]
  · by_cases ht : p ∈ before (cutoff D ε ω)
    · rw [pre,indicator_of_mem ht]
      exact hupp
    · rw [pre,indicator_of_notMem ht]
      exact (rpow_nonneg hn _).trans hupp

theorem integrate_compare (D : MarkedPRM a P F) (he : 0 < ε)
    (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hq : 1 < q)
    (hd : 0 < d) (hr : 0 < R) (hs : ξ^γ ≤ d^γ/2)
    (hu : Paths.PredictableField F.predictable u)
    (iu : Integrable (fld u) (P.prod area))
    (iq : Integrable (fun x => (fld u x)^q) (P.prod area)) :
    let V := valAt a ε ξ γ u
    let A := mean (fld u)
    let Q := mean (fun x => (fld u x)^q)
    let r := rate a ε
    ∀ᵐ ω ∂P, r/2 * A ω ≤ r*d + (r*R)*flag (hit D ε) ω +
      (tailFactor q R*r)*Q ω + factor a ε γ d R * comp D ε V ω ∧
      comp D ε (fun x => V x^q) ω ≤ ε^q*r + (ε^q*r)*Q ω := by
  let V := valAt a ε ξ γ u
  let G := fun x => (fld u x)^q
  let L := law a ε
  have ig := lift_int a ε (g:=G) ((predict hu).measurable.pow_const q) iq
  have iv := val_int_one he hξ hg hg' hu iu a
  have iv' := val_int he hξ hg hg' (zero_lt_one.trans hq) hu iq a
  have i := lift_int a ε (g:=fld u) (predict hu).measurable iu
  filter_upwards [i.prod_right_ae,ig.prod_right_ae,iv.prod_right_ae,iv'.prod_right_ae]
    with ω iu' iq' it it'
  let K := factor a ε γ d R
  let c := tailFactor q R
  let b := d + R * flag (hit D ε) ω
  have il : Integrable (fun p => lifted (fld u) (ω,p) * lowFlag a ε p.2.2) L :=
    half_int (g:=fld u) (ω:=ω) a iu'
  have ib : Integrable (fun _ : Point => b) L := integrable_const _
  have i1 : Integrable (fun _ : Point => (1:ℝ)) L := integrable_const _
  have ip : Integrable (pre D ε V ω) L := it.indicator (before_meas _)
  have ip' : Integrable (pre D ε (fun x => V x^q) ω) L := it'.indicator (before_meas _)
  have point := (show ∀ᵐ p ∂L, p ∈ (markBox a ε).carrier from
    ae_restrict_mem (markBox a ε).measurable).mono
    (fun p hp => local_compare D he hξ hg hg' hq hd hr hs u ω p hp)
  have h1 := integral_mono_ae il ((ib.add (iq'.const_mul c)).add (ip.const_mul K))
    (point.mono fun _ h => h.1)
  have h2 := integral_mono_ae ip' ((i1.add iq').const_mul (ε^q)) (point.mono fun _ h => h.2)
  change _ ≤ ∫ p, ((fun _ : Point => b) + (fun p => c * lifted G (ω,p))) p +
    K * pre D ε V ω p ∂L at h1
  rw [integral_add (ib.add (iq'.const_mul c)) (ip.const_mul K)] at h1
  simp only [Pi.add_apply] at h1 h2
  rw [integral_add ib (iq'.const_mul c),
    integral_const,smul_eq_mul,integral_const_mul,integral_const_mul] at h1
  rw [integral_const_mul,integral_add i1 iq',integral_const,smul_eq_mul,mul_one] at h2
  dsimp only [L] at h1 h2
  rw [law_mass,half_read a he,full_read a ε G,pre_int] at h1
  rw [law_mass,full_read a ε G,pre_int] at h2
  constructor
  · exact h1.trans_eq (by dsimp only [b,K,c,G]; ring)
  · exact h2.trans_eq (by dsimp only [G]; ring)

#print axioms local_compare
#print axioms integrate_compare
end DS5.Box
