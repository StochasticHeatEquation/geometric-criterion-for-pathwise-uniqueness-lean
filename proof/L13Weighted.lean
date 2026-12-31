import L13ImpulseTestOrder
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


variable {B : Integral P F T}
namespace Picard
open Unified.LinearInputs16.Unique
abbrev State (P : Measure Ω) (T : ℝ≥0) := Lp ℝ 2 (P.prod (Clock.spaceTime T))

def Represents (η : ℝ) (x : State P T) (u : ScalarField Ω) :=
  ⇑x =ᵐ[P.prod (Clock.spaceTime T)] scaled η u

def space (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (η : ℝ) : Set (State P T) :=
  {x | ∃ u : ScalarField Ω, PredictableField F u ∧ Represents η x u}

variable {x y : State P T}

def pointLimit (U : ℕ → ScalarField Ω) : ScalarField Ω :=
  fun t ω z => limUnder atTop (fun n => U n t ω z)

lemma point_pred {U : ℕ → ScalarField Ω} (hu : ∀ n, PredictableField F (U n)) :
    PredictableField F (pointLimit U) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm (n) : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => U n z.1.1 z.1.2 z.2) := hu n
  exact (StronglyMeasurable.limUnder (l:=atTop) (fun n => (hm n).stronglyMeasurable)).measurable

lemma closed (P : Measure Ω) (F : Filtration ℝ≥0 m) [F.IsRightContinuous] (T : ℝ≥0) (η : ℝ) :
    IsClosed (space P F T η) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨a,ha,hl⟩ := mem_closure_iff_seq_limit.mp hx
  choose U hu he using ha
  obtain ⟨k,hk,hc⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine ⟨pointLimit (U ∘ k),point_pred (fun n => hu (k n)),?_⟩
  filter_upwards [hc,ae_all_iff.mpr he] with p hp he'
  have h : Tendsto (fun n => U (k n) p.2.1.toNNReal p.1 p.2.2) atTop
      (𝓝 (x p / w (η/2) p.2)) := by
    refine (hp.div_const (w (η/2) p.2)).congr' (Eventually.of_forall fun n => ?_)
    simp only [he',scaled,slice,mul_div_cancel_left₀ _ (wp _ _).ne']
  simp only [scaled,slice,pointLimit,Function.comp_apply,h.limUnder_eq,mul_div_cancel₀ _ (wp _ _).ne']

lemma Represents.norm (hx : Represents η x u) (hp : PredictableField F u) :
    normη P T η u = ‖x‖ₑ := by
  rw [norm_eq hp,Lp.eNorm_def,eLpNorm_congr_ae hx]

lemma Represents.finite (hx : Represents η x u) (hp : PredictableField F u) :
    energy P T η u ≠ ∞ := by
  have he := hx.norm hp
  rw [← halfSq (energy P T η u)]
  change normη P T η u ^ 2 ≠ ∞
  rw [he]
  exact ENNReal.pow_ne_top (enorm_ne_top)

lemma Represents.field (hx : Represents η x u) (hp : PredictableField F u) (hη : 0 < η) :
    Group16Stop.FieldL2 P F T u := by
  refine ⟨hp,?_⟩
  filter_upwards [ae_lt_top (cost_meas T η hp) (hx.finite hp)] with ω hw
  exact cost_mem (slice_meas (show Tail.Pred F u from hp) ω) hw.ne hη

lemma Represents.sub (hx : Represents η x u) (hy : Represents η y v) :
    Represents η (x-y) (u-v) := by
  filter_upwards [hx,hy,Lp.coeFn_sub x y] with p hu hv he
  simp only [he,Pi.sub_apply,hu,hv,scaled,slice,mul_sub]

lemma Represents.distance (hx : Represents η x u) (hy : Represents η y v)
    (hu : PredictableField F u) (hv : PredictableField F v) :
    normη P T η (u-v) = edist x y := by
  rw [edist_eq_enorm_sub]
  exact (hx.sub hy).norm (sub_pred hu hv)

lemma embedded (hp : PredictableField F u) (hf : normη P T η u ≠ ∞) :
    ∃ x : space P F T η, Represents η x.val u := by
  have h : Measurable (scaled η u) :=
    ((wm _).comp measurable_snd).mul (Tail.Pred.meas (H:=u) hp)
  have hi : MemLp (scaled η u) 2 (P.prod (Clock.spaceTime T)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
    have he : normη P T η u ^ 2 = energy P T η u := halfSq _
    rw [energy_prod hp] at he
    exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (show normη P T η u ^ 2 ≠ ∞ from ENNReal.pow_ne_top hf) he.ge)
  exact ⟨⟨_,u,hp,hi.coeFn_toLp⟩,hi.coeFn_toLp⟩

lemma add_mem (hu : Group16Stop.FieldL2 P F T u) (hv : Group16Stop.FieldL2 P F T v) :
    Group16Stop.FieldL2 P F T (u+v) := by
  simpa only [zero_sub,sub_neg_eq_add] using hu.sub ((zero_field P F T).sub hv)

end Picard
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Picard.closed
#print axioms OrderChain.StabilityB.Picard.embedded
