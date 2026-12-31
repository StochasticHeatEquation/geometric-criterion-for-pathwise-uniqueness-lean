import L13PulsePred
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


/-- Actual scalar-field equation with possibly singular propagated inputs.
    This only specifies the random convolution and the domain on which the
    equation is asserted. -/
def Driven (B : Integral P F T) (D : Set ℝ) (A : Heat) (b u : ScalarField Ω)
    (d : Ω → Plane → ℝ) : Prop :=
  FieldL2 P F T u ∧ ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, slice u ω p =
    d ω p + B.vector (drive A T b u) T ω p

def Change (P : Measure Ω) (T : ℝ≥0) (D : Set ℝ) (d d' : Ω → Plane → ℝ)
    (z : ScalarField Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, d ω p - d' ω p = slice z ω p

lemma past (B : Integral P F T) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hτ : IsStoppingTime F (liftTime τ)) (hτσ : ∀ ω, τ ω ≤ σ ω)
    (hu : Driven B D A b u d) (hv : Driven B D A b v d') (he : Change P T D d d' z) :
    let x := onD D (diffAt τ u v)
    ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ τ ω →
      slice (diffAt τ u v) ω p = slice (Past.field B A b x + diffAt σ z 0) ω p := by
  intro x
  have ht' := ht.mono fun ω hw => (hτσ ω).trans hw
  have hx := domain_maps hD (hu.1.stopped hv.1 hτ)
  have hu' := rational_strip ht' (projected B A hb hu.1 hv.1 hτ)
  have hX := Past.field_eq B A b x hb hx
  unfold x at hX
  rw [drive_onD A T hb] at hX
  filter_upwards [hu.2,hv.2,hu',hX,he] with ω h₁ h₂ h₃ h₄ h₅
  have hm := ae_mono (strip_le T D)
  filter_upwards [h₁,h₂,h₃.filter_mono hm,h₄.filter_mono hm,h₅] with p ha hf hg hi hj hp
  have hp' := hp.trans (hτσ ω)
  have hd : slice (diffAt τ u v) ω p = slice u ω p - slice v ω p := by
    simp only [diffAt,slice,liftTime,WithTop.coe_le_coe,ite_eq_left hp,Pi.sub_apply]
  have hz : slice (diffAt σ z 0) ω p = slice z ω p := by
    simp only [diffAt,slice,liftTime,WithTop.coe_le_coe,ite_eq_left hp',Pi.sub_apply,
      Pi.zero_apply,sub_zero]
  change _ = slice (Past.field B A b x) ω p + slice (diffAt σ z 0) ω p
  rw [hd,ha,hf,hi,← hg hp,hz,← hj]
  ring

lemma stopped_estimate (B : Integral P F T) (ha : ScalarAdapted B)
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hτ : IsStoppingTime F (liftTime τ)) (hτσ : ∀ ω, τ ω ≤ σ ω)
    (hu : Driven B D A b u d) (hv : Driven B D A b v d')
    (he : Change P T D d d' z) (hp : FieldL2 P F T z)
    (hη : 0 < η) (hq : noiseRate B.a L η ≤ 1/2)
    (hf : energy P T η (diffAt τ u v) ≠ ∞) :
    energy P T η (onD D (diffAt τ u v)) ≤
      4 * energy P T η (diffAt σ z 0) := by
  let x := onD D (diffAt τ u v)
  let y := Past.field B A b x
  let Z := diffAt σ z 0
  have hx := domain_maps hD (hu.1.stopped hv.1 hτ)
  have hy : PredictableField F y := Past.field_pred B A b x hb hx ha
  have hz : PredictableField F Z :=
    (hp.stopped (zero_field P F T) hs).pred
  have hxf : energy P T η x ≠ ∞ := ne_top_of_le_ne_top hf (domain_energy P T η D _)
  have he : energy P T η x ≤ energy P T η (y+Z) := by
    refine le_trans ?_ (domain_energy P T η D (y+Z))
    apply lintegral_mono_ae
    filter_upwards [past B hD hb ht hτ hτσ hu hv he] with ω hw
    unfold x
    rw [domain_cost T hD,domain_cost T hD]
    apply lintegral_mono_ae
    filter_upwards [hw] with p hp
    by_cases h : p.1.toNNReal ≤ τ ω
    · rw [hp h]
    have he : ¬(p.1.toNNReal : WithTop ℝ≥0) ≤ liftTime τ ω :=
      fun hle => h (WithTop.coe_le_coe.mp hle)
    simp only [slice,diffAt,ite_eq_right he,mul_zero,eNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_le]
  have hi : normη P T η x ≤ 2 * normη P T η Z := by
    apply absorb (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hxf) hq
    exact (ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)).trans
      ((norm_add (P:=P) hy hz T η).trans
        (add_le_add (noise_norm B A hb hx hη hxf) le_rfl))
  have hsq := pow_le_pow_left₀ zero_le hi 2
  rw [mul_pow,normη,normη,halfSq,halfSq] at hsq
  norm_num at hsq
  exact hsq

lemma single_estimate (B : Integral P F T) (ha : ScalarAdapted B)
    (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hu : Driven B D A b u d) (hv : Driven B D A b v d')
    (he : Change P T D d d' z) (hp : FieldL2 P F T z)
    (hη : 0 < η) (hq : noiseRate B.a L η ≤ 1/2) :
    energy P T η (onD D (diffAt σ u v)) ≤
      4 * energy P T η (diffAt σ z 0) := by
  let τ := fun n => cut σ (u-v) n
  have hd := hu.1.sub hv.1
  have hs' (n) := cut_stop hs hd.pred n
  let X := fun n ω => cost T η (slice (onD D (diffAt (τ n) u v)) ω)
  have hmono : Monotone X := by
    intro i j hij ω
    have he : liftTime (τ i) ω ≤ liftTime (τ j) ω := by
      unfold τ
      rw [cut_eq,cut_eq]
      exact min_le_min le_rfl (energyStop_mono (u-v) hij ω)
    unfold X
    rw [domain_cost T hD,domain_cost T hD]
    apply lintegral_mono
    intro p
    by_cases h : (p.1.toNNReal : WithTop ℝ≥0) ≤ liftTime (τ i) ω
    · simp only [slice,diffAt,ite_eq_left h,ite_eq_left (h.trans he),le_refl]
    simp only [slice,diffAt,ite_eq_right h,mul_zero,eNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_le]
  have hm n : Measurable (X n) :=
    cost_meas T η (domain_pred hD (hu.1.stopped hv.1 (hs' n)).pred)
  refine le_trans (b:=∫⁻ ω, ⨆ n, X n ω ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [cut_cover hd ht] with ω hw
    obtain ⟨n,hn⟩ := hw
    refine le_trans ?_ (le_iSup (fun i => X i ω) n)
    unfold X τ
    rw [domain_cost T hD,domain_cost T hD]
    apply lintegral_mono
    intro p
    simp only [slice,diffAt,liftTime,hn]
    exact le_rfl
  rw [lintegral_iSup hm hmono]
  apply iSup_le
  intro n
  have hf := cut_bound (P:=P) (T:=T) σ n (hu.1.stopped hv.1 (hs' n)).pred hη
  exact stopped_estimate B ha hD hb hs ht (hs' n) (cut_le _ _ _) hu hv he hp hη hq hf


end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.single_estimate
