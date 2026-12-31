import Unified.Theory10.Predictable
import Unified.BridgeCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)
    {f g : Ω × Point → ℝ} {σ : Ω → WithTop ℝ≥0}

omit m in
theorem stopped_retained (hf : RetainedOn B f) (τ : Ω → WithTop ℝ≥0) :
    RetainedOn B (stopped τ f) := by
  intro z hz
  simp [stopped,indicator,hf z hz]

def capPiece (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hσ : IsStoppingTime F σ)
    (hf : MemLp (stopped σ f) 2 ((capMeasure D B).prod (intensity a))) (t : ℝ≥0) :=
  retainedIntegral D B ((h.stopped hσ).stopped (isStoppingTime_const F t))
    (stopped_retained B (stopped_retained B hs σ) _)
    (stopped_memLp (isStoppingTime_const F t) hf)

theorem stopped_switch (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (L : Localization a P F f) (hσ : IsStoppingTime F σ)
    (hf : MemLp (stopped σ f) 2 (P.prod (intensity a))) (t : ℝ≥0) :
    ∀ᵐ ω ∂capMeasure D B, (t : WithTop ℝ≥0) ≤ σ ω →
      D.localized h L t ω = capPiece D B h hs hσ (square_switch D B hf) t ω := by
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  filter_upwards [hac.ae_le (D.localized_agrees h L hσ hf t),
    hac.ae_le (D.process_ae (h.stopped hσ) hf t),
    predictable_switch D B ((h.stopped hσ).stopped (isStoppingTime_const F t))
      (stopped_retained B (stopped_retained B hs σ) _)
      (stopped_memLp (isStoppingTime_const F t) hf)] with ω ha hb hc
  exact fun hw => (ha hw).trans (hb.trans hc.symm)

def capStops (L : Localization a P F f) : Localization a (capMeasure D B) F f :=
  ⟨L.seq,L.stop,fun n => square_switch D B (L.square n),
    fun t => (Measure.absolutelyContinuous_of_le_smul (cap_le D B)).ae_le (L.cover t)⟩

open Classical in
def capLocal (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (L : Localization a (capMeasure D B) F f) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if hw : ∃ n, (t : WithTop ℝ≥0) ≤ L.seq n ω then
    capPiece D B h hs (L.stop (Nat.find hw)) (L.square (Nat.find hw)) t ω
  else 0

theorem localized_switch (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (L : Localization a P F f) (t : ℝ≥0) :
    D.localized h L t =ᵐ[capMeasure D B] capLocal D B h hs (capStops D B L) t := by
  classical
  filter_upwards [(capStops D B L).cover t,ae_all_iff.mpr fun n =>
    stopped_switch D B h hs L (L.stop n) (L.square n) t] with ω hw he
  rw [capLocal,dite_eq_left hw]
  exact he (Nat.find hw) (Nat.find_spec hw)

theorem local_congr (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (k : MarkedPredictable F g) (ks : RetainedOn B g)
    (L : Localization a P F f) (K : Localization a P F g) (t : ℝ≥0)
    (he : ∀ᵐ z ∂(capMeasure D B).prod (intensity a), z.2.1 ∈ Ioc 0 t → f z = g z) :
    D.localized h L t =ᵐ[capMeasure D B] D.localized k K t := by
  have aux (i j : ℕ) :
      ∀ᵐ ω ∂capMeasure D B, (t : WithTop ℝ≥0) ≤ L.seq i ω →
        (t : WithTop ℝ≥0) ≤ K.seq j ω → D.localized h L t ω = D.localized k K t ω := by
    let τ := L.seq i ⊓ K.seq j
    have ht : IsStoppingTime F τ := (L.stop i).min (K.stop j)
    have hf : MemLp (stopped τ f) 2 (P.prod (intensity a)) := by
      rw [← stopped_stopped (show τ ≤ L.seq i from inf_le_left)]
      exact stopped_memLp ht (L.square i)
    have hg : MemLp (stopped τ g) 2 (P.prod (intensity a)) := by
      rw [← stopped_stopped (show τ ≤ K.seq j from inf_le_right)]
      exact stopped_memLp ht (K.square j)
    have eq : capPiece D B h hs ht (square_switch D B hf) t =
        capPiece D B k ks ht (square_switch D B hg) t := by
      unfold capPiece retainedIntegral
      apply congrArg (capIntegral D B)
      apply Subtype.ext
      refine MemLp.toLp_congr (stopped_memLp (isStoppingTime_const F t) (square_switch D B hf))
        (stopped_memLp (isStoppingTime_const F t) (square_switch D B hg)) ?_
      filter_upwards [he] with z hz
      by_cases hu : z ∈ untilSet (fun _ : Ω => (t : WithTop ℝ≥0))
      · have ee := hz ⟨hu.1,WithTop.coe_le_coe.mp hu.2⟩
        simp [stopped,indicator,ee]
      exact (indicator_of_notMem hu (stopped τ f)).trans (indicator_of_notMem hu (stopped τ g)).symm
    filter_upwards [stopped_switch D B h hs L ht hf t,stopped_switch D B k ks K ht hg t]
      with ω hx hy
    intro hi hj
    have hw : (t : WithTop ℝ≥0) ≤ τ ω := le_min hi hj
    rw [hx hw,hy hw,eq]
  filter_upwards [(capStops D B L).cover t,(capStops D B K).cover t,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => aux i j] with ω hx hy hu
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact hu i j hi hj

end Unified.Theory10
#print axioms Unified.Theory10.localized_switch
#print axioms Unified.Theory10.local_congr
