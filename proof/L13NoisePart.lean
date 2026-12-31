import L13Closed
import L13Continuity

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

def RepresentsInput (hD : ValidDomain D) (b : ScalarField Ω) (X : ℝ≥0 → Ω → H)
    (s t : ℝ≥0) (c : Fin R.width → Time P) : Prop :=
  ∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] Innovations.integrand R (domProof D hD) b X s t i r

variable {c d : Fin R.width → Time P} {x y : Ω → H}

lemma RepresentsInput.prefix (ht : RepresentsInput (R:=R) hD b X 0 t c)
    (hs : RepresentsInput (R:=R) hD b X 0 s d) (hst : s ≤ t) :
    (fun i => part (Iic (s:ℝ)) measurableSet_Iic (c i)) =
      (fun i => applyTime (op hD s t) (d i)) := by
  funext i
  let A := op hD s t
  apply Lp.ext
  filter_upwards [part_ae (measurableSet_Iic (a:=(s:ℝ))) (c i),
    (A.compLpL 2 P).coeFn_compLp (d i),ht i,hs i] with r hp hm hc hd
  change part _ _ _ r = (A.compLpL 2 P).compLp (d i) r
  rw [hp,hm]
  apply Lp.ext
  filter_upwards [hc,hd,A.coeFn_compLp (d i r),Lp.coeFn_zero H 2 P] with ω hc' hd' hm' hz
  change _ = A.compLp (d i r) ω
  rw [hm',hd']
  simp only [Innovations.integrand]
  split_ifs with hi
  · have hr : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr hi.2
    rw [indicator_of_mem (mem_Iic.mpr hi.2),hc',Innovations.integrand,
      if_pos (show r ∈ Ioc ((0:ℝ≥0):ℝ) (t:ℝ) from
        ⟨hi.1,hi.2.trans (NNReal.coe_le_coe.mpr hst)⟩)]
    exact (op_comp hD hr hst _).symm
  rw [map_zero]
  by_cases hr : r ≤ (s:ℝ)
  · rw [indicator_of_mem (mem_Iic.mpr hr),hc',Innovations.integrand,if_neg]
    exact fun h => hi ⟨h.1,hr⟩
  rw [indicator_of_notMem (show r ∉ Iic (s:ℝ) from hr),hz]
  rfl

lemma RepresentsInput.after (ht : RepresentsInput (R:=R) hD b X 0 t c) (s : ℝ≥0) :
    RepresentsInput (R:=R) hD b X s t (fun i => part (Ioi (s:ℝ)) measurableSet_Ioi (c i)) := by
  intro i
  filter_upwards [part_ae (measurableSet_Ioi (a:=(s:ℝ))) (c i),ht i] with r hp hc
  rw [hp]
  by_cases hr : (s:ℝ) < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr)]
    filter_upwards [hc] with ω hw
    have h₀ := lt_of_le_of_lt s.coe_nonneg hr
    simp [hw,Innovations.integrand,hr,h₀]
  rw [indicator_of_notMem (show r ∉ Ioi (s:ℝ) from hr)]
  filter_upwards [Lp.coeFn_zero H 2 P] with ω hw
  simp [hw,Innovations.integrand,hr]

theorem noise_increment (ht : RepresentsInput (R:=R) hD b X 0 t c)
    (hs : RepresentsInput (R:=R) hD b X 0 s d) (hst : s ≤ t)
    (hu : Ito R W 0 t c y) (hv : Ito R W 0 s d x) :
    ∃ k : Fin R.width → Time P, RepresentsInput (R:=R) hD b X s t k ∧
      Ito R W s t k (fun ω => y ω - op hD s t (x ω)) := by
  let A := op hD s t
  have h₁ := hv.closed.map A
  change Closed W 0 s (fun i => applyTime (op hD s t) (d i)) _ at h₁
  rw [← ht.prefix hs hst] at h₁
  have h₂ := hu.closed.tail hst h₁
  refine ⟨_,ht.after s,h₂.ito ?_ ?_⟩
  · have hx : Measurable[F t] x := hv.right.mono (F.mono hst) le_rfl
    have hy := hu.right
    letI : MeasurableSpace Ω := F t
    exact hy.sub (A.continuous.measurable.comp hx)
  filter_upwards [Lp.coeFn_sub (hu.mem.toLp _) (A.compLpL 2 P (hv.mem.toLp _)),
    hu.mem.coeFn_toLp,A.coeFn_compLp (hv.mem.toLp _),hv.mem.coeFn_toLp] with ω hp hy hx hz
  rw [hp,Pi.sub_apply,hy]
  change _ - A.compLp (hv.mem.toLp _) ω = _
  rw [hx,hz]

end AnyRank.Caps
#print axioms AnyRank.Caps.noise_increment
