import MPMaskExists
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP.Shared
open OrderChain.Rank (H)
open Refinement Refinement.Cross
open AnyRank.MP
set_option maxHeartbeats 1200000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {W : Driver P F R}
  {c k : Fin R.width → Time P} {v : Ω → H}

variable (σ : Ω → ℝ≥0) (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))

/-- The same refinements approximate both inputs. Repeated nodes are allowed. -/
theorem shared_steps (h : Ito R W s t c v) :
    ∃ (d : ℕ → Sample R P F s t) (k : Fin R.width → Time P),
      (∀ i, Tendsto (fun n => input (d n) i) atTop (𝓝 (c i))) ∧
      (∀ i, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, k i r ω = if r ≤ (σ ω:ℝ) then c i r ω else 0) ∧
      (∀ i, Tendsto (fun n => input (cutSample σ (d n) hσ) i) atTop (𝓝 (k i))) := by
  obtain ⟨p,hp,_⟩ := h.approx
  let d := fun n => fine (p n) n
  have hd (i : Fin R.width) : Tendsto (fun n => input (d n) i) atTop (𝓝 (c i)) :=
    (hp i).congr' (Eventually.of_forall fun n => (fine_eq (p n) n i).symm)
  have he : Tendsto (fun n : ℕ => (t:ℝ) * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (t:ℝ)
  have aux (i : Fin R.width) := mask_exists σ hσ he
    (fun n => input (cutSample σ (d n) hσ) i) (fun n => input (d n) i) (c i)
    (fun n => cut_read σ hσ (d n) i (fine_small (p n) n)) (hd i)
  choose k hk ht using aux
  exact ⟨d,k,hd,hk,ht⟩

include hσ in
theorem stop_graph (h : Ito R W s t c v) :
    ∃ (k : Fin R.width → Time P) (w : Ω → H),
      (∀ i, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, k i r ω = if r ≤ (σ ω:ℝ) then c i r ω else 0) ∧
      Ito R W s t k w ∧ ∀ᵐ ω ∂P, t ≤ σ ω → v ω = w ω := by
  obtain ⟨d,k,hc,hk,hd⟩ := shared_steps σ hσ h
  obtain ⟨w,hw,ha⟩ := stopped_of_steps W σ hσ h d hc hd
  exact ⟨k,w,hk,hw,ha⟩

open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.LinearInputs16.Unique
open Unified.Couple.Lip Unified.Group16Stop SheTheorem
variable {A : Heat} {Q : Rows A} {hd : KernelDom Q}
  {X : ℝ≥0 → Ω → H} {b' : ScalarField Ω}

include hσ in
theorem stop_heat (h : Ito R W s t c v)
    (hc : ∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] Innovations.integrand R hd b' X s t i r) :
    ∃ (k : Fin R.width → Time P) (w : Ω → H),
      (∀ i, ∀ᵐ r ∂volume, ⇑(k i r) =ᵐ[P]
        Innovations.integrand R hd (stopField (liftTime σ) b') X s t i r) ∧
      Ito R W s t k w ∧ ∀ᵐ ω ∂P, t ≤ σ ω → v ω = w ω := by
  obtain ⟨k,w,hk,hw,ha⟩ := stop_graph σ hσ h
  refine ⟨k,w,?_,hw,ha⟩
  intro i
  filter_upwards [hc i,hk i] with r hr he
  filter_upwards [hr,he] with ω h₁ h₂
  rw [h₂,h₁]
  by_cases hm : r ∈ Ioc (s:ℝ) (t:ℝ)
  · have hp := Real.toNNReal_pos.mpr (lt_of_le_of_lt s.coe_nonneg hm.1)
    by_cases hle : r ≤ (σ ω:ℝ)
    · have hl : 0 < r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω :=
        ⟨hp,WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hle)⟩
      simp only [if_pos hle,Innovations.integrand,stopField,ite_eq_left hl]
    have hn : ¬(0 < r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω) :=
      fun a => hle (Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp a.2))
    simp only [if_neg hle,Innovations.integrand,ite_eq_left hm,stopField,ite_eq_right hn,
      mul_zero,zero_mul,Caps.act_zero,map_zero]
  simp [Innovations.integrand,hm]

#print axioms shared_steps
#print axioms stop_graph
#print axioms stop_heat
end AnyRank.MP.Shared
