import G19Stage

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.LinearInputs16
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T l r s : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {A : Segment} {μ : Start Ω} {b u : Field Ω}
    {Xm Xp X : ℝ≥0 → Start Ω}

variable {V : Family Ω Conv.Space} {S : Family Ω ℝ}

theorem subdomain (h : t ≤ l) (k : r ≤ T) :
    strip l r ≤ strip t T := by
  rw [strip_eq,strip_eq]
  exact Measure.restrict_mono
    (preimage_mono (Ioc_subset_Ioc (NNReal.coe_le_coe.mpr h) (NNReal.coe_le_coe.mpr k))) le_rfl

theorem restrict_time (R : Restriction P F t T C Θ) (h : t ≤ l) (k : r ≤ T) :
    Restriction P F l r C Θ :=
  ⟨F.mono h _ R.event,R.meas,R.dom,fun s hs he => R.past s (h.trans hs) (he.trans k)⟩

theorem restrict_bound (hb : BoundedMultiplier F t T α b) (h : t ≤ l) (k : r ≤ T) :
    BoundedMultiplier F l r α b := by
  have sub : Ioc l r ⊆ Ioc t T := Ioc_subset_Ioc h k
  obtain ⟨B,hB,he⟩ := hb.bound
  refine ⟨hb.pred_b,⟨B,hB,fun s hs => he s (sub hs)⟩,?_⟩
  exact hb.support.imp_right fun ⟨j,hj⟩ => ⟨j,fun s hs => hj s (sub hs)⟩

theorem restrict_same (hb : sameMultiplier P C Θ t T bm bp) (h : t ≤ l) (k : r ≤ T) :
    sameMultiplier P C Θ l r bm bp :=
  hb.mono fun _ h' => h'.filter_mono (ae_mono (subdomain h k))

theorem restrict_good (hu : good P F t T u) (h : t ≤ l) (k : r ≤ T) : good P F l r u :=
  ⟨hu.1,hu.2.mono fun _ h' => h'.mono_measure (subdomain h k)⟩

theorem stage_pull (ha : α ≤ 2) (R : Restriction P F t T C Θ)
    (eq : ∀ᵐ w ∂P.restrict C, μm (Θ w) = μp w)
    (hb : BoundedMultiplier F t T α bm) (eb : sameMultiplier P C Θ t T bm bp)
    (det : Determined P t T (V t T)) (rule : RestrictedRule P F C Θ t T α (operatorAt P t T (V t T)))
    (h : Stage A P F t T V S μm bm um Xm) :
    Equation A.flow (V t T) P t T (init A [] t (C.indicator μp)) bp (star t T C Θ um) := by
  obtain ⟨M,hM,hf⟩ := h.field
  have mc := F.le t _ R.event
  let K := A.flow.vector T
  have fut := restricts_of_rule ha rule (whole_bound A.flow T) hb um h.energy
  have e := (operator_respects P t T (V t T) _ _ (drive_star mc eb K um)).trans fut
  have hM' := evaluate det (onPlane_asField _) hM
  filter_upwards [e,R.pull_ae hM',R.pull_ae hf,(ae_restrict_iff' mc).mp eq] with w hw h1 h2 h3
  by_cases hw' : w ∈ C
  · rw [indicator_of_mem hw',h1 hw'] at hw
    filter_upwards [h2 hw'] with p hp
    rw [clip_star,indicator_of_mem hw',hw,hp]
    simp only [init,stages,List.foldl_nil,indicator_of_mem hw',h3 hw']
  rw [indicator_of_notMem hw'] at hw
  have zero : ⇑(0 : Conv.Space) =ᵐ[Clock.spaceTime T] 0 :=
    (Lp.coeFn_zero ℝ 2 (volume : Measure Plane)).filter_mono
      (ae_mono (LinearInputs16.time_le T))
  filter_upwards [zero] with p hp
  rw [clip_star,indicator_of_notMem hw',hw,hp]
  simp [init,stages,hw',Flow.seed]


theorem test_pull (ha : α ≤ 2) (R : Restriction P F t s C Θ)
    (eq : ∀ᵐ w ∂P.restrict C, μm (Θ w) = μp w)
    (hb : BoundedMultiplier F t s α bm) (eb : sameMultiplier P C Θ t s bm bp)
    (det : Determined P t s (S t s))
    (rule : RestrictedRule P F C Θ t s α (operatorAt P t s (S t s)))
    (h : Stage A P F t T V S μm bm um Xm) (hs : s ∈ Icc t T) (q : ℚ) :
    ∀ᵐ w ∂P.restrict C, cdf (Xm s (Θ w)) q = initialRead A t s q (μp w) +
      operatorAt P t s (S t s) (drive (observe A s q) bp (star t T C Θ um)) w := by
  obtain ⟨N,hN,hn⟩ := h.test s hs q
  have mc := F.le t _ R.event
  have fut := restricts_of_rule ha rule (observe_bound A s q) hb um
    (restrict_good h.energy le_rfl hs.2)
  have en : equalOn P t s (drive (observe A s q) bp (star t T C Θ um))
      (drive (observe A s q) bp (star t s C Θ um)) := by
    filter_upwards with w
    have eq' := (read_star (t:=t) (T:=T) (C:=C) (Θ:=Θ) um w).filter_mono
      (ae_mono (subdomain le_rfl hs.2))
    filter_upwards [eq',read_star (t:=t) (T:=s) (C:=C) (Θ:=Θ) um w] with p h1 h2
    simp only [drive,h1,h2]
  have co := operator_respects P t s (S t s)
  have e := (co _ _ en).trans ((co _ _ (drive_star mc eb (observe A s q) um)).trans fut)
  have hN' := evaluate det (onPlane_asField _) hN
  filter_upwards [ae_restrict_mem mc,eq,ae_restrict_of_ae e,(transport R).pull hn,
    (transport R).pull hN'] with w hw hi he hx hy
  rw [indicator_of_mem hw,hy] at he
  rw [hx,he,hi]

end SHEUnified.Group19.Killed.Full
end
