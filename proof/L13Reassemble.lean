import L13Bounded

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}


variable {V : ℝ≥0 → Ω → H}

def residual (hD : ValidDomain D) (g : Ω → ℝ → H) (X : ℝ≥0 → Ω → H) (t : ℝ≥0) (ω : Ω) :=
  X t ω - op hD 0 t (X 0 ω) - drift hD 0 t (g ω)

def reassemble (hD : ValidDomain D) (g : Ω → ℝ → H) (X V : ℝ≥0 → Ω → H)
    (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : H :=
  initTerm hD (X 0) σ t ω + drift hD 0 t (capped σ g ω) + V t ω

lemma drift_unstop (hD : ValidDomain D) {ω : Ω} (h : t ≤ σ ω) :
    drift hD 0 t (capped σ g ω) = drift hD 0 t (g ω) := by
  rw [drift_eq,drift_eq]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hh : r ∈ Ioc (0:ℝ) (σ ω:ℝ) := ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr h)⟩
  simp only [capped,indicator_of_mem hh]

lemma reassemble_agrees (hp : 0 < t)
    (hh : ∀ᵐ ω ∂P, t ≤ σ ω → V t ω = residual hD g X t ω) :
    ∀ᵐ ω ∂P, t ≤ σ ω → reassemble hD g X V σ t ω = X t ω := by
  filter_upwards [hh] with ω hw h
  rw [reassemble,initTerm,beginAt,ite_eq_left (hp.trans_le h),drift_unstop hD h,hw h,residual]
  abel

lemma reassemble_meas (hD : ValidDomain D) (hx : Measurable[F 0] (X 0))
    (hw : PredictableField F w) (he : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (ht : t ≤ T) (hm : Measurable[F t] (V t)) :
    Measurable[F t] (reassemble hD g X V σ t) := by
  have hi := init_meas hD hσ hx t
  have hd := drift_meas hD (hw.stopField hσ) (he.stopped σ) (s:=0) bot_le ht
  letI : MeasurableSpace Ω := F t
  exact (hi.add hd).add hm

lemma noise_zero {f : Fin R.width → Time P} {v : Ω → H}
    (hc : RepresentsInput (R:=R) hD b X 0 0 f) (hv : Ito R W 0 0 f v) :
    v =ᵐ[P] fun _ => 0 := by
  have hh (i) : f i = 0 := by
    apply Lp.ext
    filter_upwards [hc i,Lp.coeFn_zero (Random P) 2 (volume:Measure ℝ)] with r hr hz
    rw [hz]
    apply Lp.ext
    filter_upwards [hr,Lp.coeFn_zero H 2 P] with ω hw hw'
    simp [hw,Innovations.integrand]
  have he := hv.closed.inner hv.closed
  simp only [hh,inner_zero_left,Finset.sum_const_zero,real_inner_self_eq_norm_sq] at he
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  filter_upwards [hv.mem.coeFn_toLp,Lp.coeFn_zero H 2 P] with ω hw he'
  rw [← hw,hz,he']
  rfl

lemma noise_regular (hc : ∀ t, t ≤ T → RepresentsInput (R:=R) hD b X 0 t (c t))
    {M : ℝ × Ω → ℝ} (h : EnergyBound P R hD T b X M)
    (hv : ∀ t, t ≤ T → Ito R W 0 t (c t) (V t)) : MeanContinuous P T V := by
  have he (t : ℝ≥0) : ∃ f : Random P, (t ≤ T → ⇑f =ᵐ[P] V t) ∧
      (t ≤ T → Closed W 0 t (c t) f) := by
    by_cases ht : t ≤ T
    · exact ⟨_,fun _ => (hv _ ht).mem.coeFn_toLp,fun _ => (hv _ ht).closed⟩
    exact ⟨0,fun h => (ht h).elim,fun h => (ht h).elim⟩
  choose f hf hf' using he
  exact ⟨f,hf,noise_continuous hc h hf'⟩

lemma reassemble_increment (hD : ValidDomain D) (h : s ≤ t) (ht : t ≤ T)
    (hg : Density P T g) (X V : ℝ≥0 → Ω → H) (σ : Ω → ℝ≥0) :
    innovation (op hD s t) (fun ω => drift hD s t (capped σ g ω))
      (reassemble hD g X V σ s) (reassemble hD g X V σ t) =ᵐ[P]
      (fun ω => V t ω - op hD s t (V s ω)) := by
  filter_upwards [capped_mem σ hg] with ω hh
  rw [innovation,reassemble,reassemble,initTerm,initTerm,map_add,map_add,
    op_comp hD (show (0:ℝ≥0) ≤ s from bot_le) h,drift_split hh hD h ht]
  abel

end AnyRank.Caps
#print axioms AnyRank.Caps.reassemble_increment
#print axioms AnyRank.Caps.noise_regular
