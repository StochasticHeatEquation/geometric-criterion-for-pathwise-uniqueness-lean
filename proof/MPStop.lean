import MPLocal
import MPSupport
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP
open OrderChain.Rank (H)
open Refinement Coordinate
set_option maxHeartbeats 500000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


open Unified.Group16Stop
variable {σ : Ω → ℝ≥0} {W : Driver P F R}
  {c d : Fin R.width → Time P} {v w : Ω → H}

/-- Locality for the actual graph on an arbitrary common interval, without
    synchronization of the two elementary approximating sequences. -/
theorem stop_eq (hσ : IsStoppingTime F (liftTime σ))
    (h : Ito R W s t c v) (k : Ito R W s t d w)
    (he : ∀ i, ∀ᵐ r ∂volume.restrict (Ioc (s:ℝ) (t:ℝ)), ∀ᵐ ω ∂P,
      r ≤ (σ ω:ℝ) → c i r ω = d i r ω) :
    ∀ᵐ ω ∂P, t ≤ σ ω → v ω = w ω := by
  obtain ⟨p,hp,hv⟩ := h.approx
  obtain ⟨q,hq,hw⟩ := k.approx
  have hz (i : Fin R.width) : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P,
      r ≤ (σ ω:ℝ) ∨ t ≤ σ ω → (c i - d i) r ω = 0 := by
    filter_upwards [support h i,support k i,Lp.coeFn_sub (c i) (d i),
      (ae_restrict_iff' measurableSet_Ioc).mp (he i)] with r h₁ h₂ h₃ hr
    rw [h₃,Pi.sub_apply]
    by_cases ha : r ∈ Ioc (s:ℝ) (t:ℝ)
    · filter_upwards [hr ha,Lp.coeFn_sub (c i r) (d i r)] with ω hω he' hh
      rw [he',Pi.sub_apply,sub_eq_zero]
      exact hω (hh.elim id fun ht => ha.2.trans (NNReal.coe_le_coe.mpr ht))
    rw [h₁ ha,h₂ ha,sub_zero]
    exact (Lp.coeFn_zero H 2 P).mono fun _ e _ => e
  have ha := stable (T:=t) hσ (fun n => input (p n) - input (q n))
    (fun n => value (p n) W - value (q n) W) (c-d) (h.mem.toLp v - k.mem.toLp w)
    (fun n => (sample W (p n)).sub (sample W (q n))) (fun i => (hp i).sub (hq i)) (hv.sub hw) hz
  filter_upwards [ha,Lp.coeFn_sub (h.mem.toLp v) (k.mem.toLp w),h.mem.coeFn_toLp,k.mem.coeFn_toLp]
    with ω hω h₁ h₂ h₃ ht
  have h' := hω ht
  rwa [h₁,Pi.sub_apply,h₂,h₃,sub_eq_zero] at h'
#check stop_eq
#print axioms stop_eq
