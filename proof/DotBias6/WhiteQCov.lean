import DotBias6.WhiteNoiseCut
import DotBias6.WhiteQPaths
import DotBias6.WhiteTail
import Unified.Theory05.ProductJoint
import Unified.Local16.Relative
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cov_adapted {K : Theory05.Walsh.Field Ω}
    (ph : PredictableField F H) (pk : PredictableField F K) : Adapted F (cov H K) := by
  intro t
  let : MeasurableSpace Ω := F t
  let c (s : ℝ) : Iic t := ⟨min s.toNNReal t,mem_Iic.mpr (min_le_right s.toNNReal t)⟩
  have hc : Measurable c := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hp : @Measurable (Ω × ℝ × ℝ) (ℝ≥0 × Ω) _ F.predictable
      (fun p => ((c p.2.1).val,p.1)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      ((hc.comp measurable_snd.fst).prodMk measurable_fst)
  have hm : Measurable (fun p : Ω × ℝ × ℝ =>
      H (c p.2.1) p.1 p.2.2 * K (c p.2.1) p.1 p.2.2) :=
    (ph.comp (hp.prodMk measurable_snd.snd)).mul (pk.comp (hp.prodMk measurable_snd.snd))
  have he : cov H K t = fun ω => ∫ z : ℝ × ℝ,
      H (c z.1) ω z.2 * K (c z.1) ω z.2 ∂slab t := by
    funext ω
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=(t:ℝ))))]
      with z hz
    have h : z.1 ∈ Ioc (0:ℝ) t := hz
    simp only [c,readAt,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr h.2)]
  rw [he]
  have : SFinite (slab t) := by unfold slab; infer_instance
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=slab t)).measurable

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cov_cont {K : Theory05.Walsh.Field Ω} (reg : ContinuousEnergy F P) (ph : PredictableField F H) (pk : PredictableField F K)
    (lh : LocallySquareIntegrable P H) (lk : LocallySquareIntegrable P K) :
    ∀ᵐ ω ∂P, Continuous (fun t => cov H K t ω) := by
  let J (i : Fin 2) := if i = 0 then H else K
  have p (i) : PredictableField F (J i) := by unfold J; split <;> assumption
  have l (i) : LocallySquareIntegrable P (J i) := by unfold J; split <;> assumption
  let c := fun _ : Fin 2 => (1:ℝ)
  let R (t : ℝ≥0) (ω : Ω) := (energy (mix J c) t ω - energy H t ω - energy K t ω) / 2
  have he : ∀ᵐ ω ∂P, ∀ t, cov H K t ω = R t ω := by
    filter_upwards [energy_gram p l c] with ω h t
    have hh : cov H H t ω = energy H t ω := by rw [energy_eq ph]; simp only [sq,cov]
    have hk : cov K K t ω = energy K t ω := by rw [energy_eq pk]; simp only [sq,cov]
    have hs : cov K H t ω = cov H K t ω := by
      unfold cov
      simp only [mul_comm (readAt K ω _) (readAt H ω _)]
    unfold R
    rw [h t]
    simp [gramPath,Fin.sum_univ_two,c,J,hh,hk,hs]
    ring
  filter_upwards [he,reg ph lh,reg pk lk,
    reg (pred_mix p c) (local_mix p l c)] with ω h a b g
  simp_rw [h]
  exact ((g.sub a).sub b).div_const 2

#print axioms cov_adapted
#print axioms cov_cont
end DotBias6
