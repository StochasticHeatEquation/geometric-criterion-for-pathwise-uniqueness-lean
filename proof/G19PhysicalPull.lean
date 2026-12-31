import G19WhiteFull

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv

noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {V : Graph Ω Conv.Space} {S : Graph Ω ℝ}
    {K : Flow} {μ : Start Ω} {b u v' : Field Ω}

variable {A : Segment} {L : List (ℝ≥0 × Segment)} {Y : Process Ω}

structure Inputs (P : Measure Ω) (F : Filtration ℝ≥0 m) (C Cm : Set Ω) (Θ : Ω → Ω)
    (t T : ℝ≥0) (α : ℝ)
    (μm μp : Start Ω) (bm bp : Field Ω) (Ym Yp Mm Mp : Process Ω) : Prop where
  R : Restriction P F t T C Θ
  minus_event : MeasurableSet[F t] Cm
  maps : MapsTo Θ C Cm
  ht : t ≤ T
  meas_m : Measurable[F t] μm
  meas_p : Measurable[F t] μp
  start : ∀ᵐ w ∂P.restrict C, μm (Θ w) = μp w
  bmo : BoundedMultiplier F t T α bm
  bpo : BoundedMultiplier F t T α bp
  nnm : ∀ s ∈ Ioc t T, ∀ w y, 0 ≤ bm s w y
  nnp : ∀ s ∈ Ioc t T, ∀ w y, 0 ≤ bp s w y
  mult : ∀ᵐ z ∂(P.restrict C).prod (strip t T), read bm (Θ z.1) z.2 = read bp z.1 z.2
  ym : Right P t T Ym
  yp : Right P t T Yp
  mm : Right P t T Mm
  mp : Right P t T Mp
  em : FixedPull P C Θ t T Mm Mp


def init (A : Segment) (L : List (ℝ≥0 × Segment)) (t : ℝ≥0) (μ : Start Ω) :=
  fun w => (stages A L).seed A.domain t (μ w)

def mass (A : Segment) (L : List (ℝ≥0 × Segment)) (s : ℝ≥0) :=
  (stages A L).scalar (active A L s) s

def massStart (A : Segment) (L : List (ℝ≥0 × Segment)) (t s : ℝ≥0) (μ : Start Ω) :=
  fun w => (stages A L).massSeed A.domain (active A L s) t s (μ w)

/-- The mild equation with the source-variable physical propagator and
native stochastic integral graphs. The endpoint test is a second equation
for each deterministic observation, including the initial and final times. -/
structure Evolution (A : Segment) (L : List (ℝ≥0 × Segment))
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (V : Graph Ω Conv.Space) (S : Graph Ω ℝ) (μ : Start Ω)
    (b u : Field Ω) (Y : Process Ω) : Prop where
  energy : good P F t T u
  field : ∃ M, V (asField (drive ((stages A L).vector T) b u)) M ∧
    ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      read (timeWindow t T u) w p = init A L t μ w p + M T w p
  test : ∀ s ∈ Icc t T, ∃ N, S (asField (drive (mass A L s) b u)) N ∧
    ∀ᵐ w ∂P, Y s w = massStart A L t s μ w + N T w

theorem clip_star (C : Set Ω) (Θ : Ω → Ω) (u : Field Ω) (t T : ℝ≥0) (w : Ω) (p : Plane) :
    read (timeWindow t T (star t T C Θ u)) w p =
    C.indicator (fun z => read (timeWindow t T u) (Θ z) p) w := by
  by_cases hw : w ∈ C
  · by_cases h : p.1.toNNReal ∈ Ioc t T
    · have hh : (p.1.toNNReal,w) ∈ Ioc t T ×ˢ C := ⟨h,hw⟩
      simp only [read,timeWindow,if_pos h,star,indicator_of_mem hh,indicator_of_mem hw]
    simp [read,timeWindow,h,hw]
  have hh : (p.1.toNNReal,w) ∉ Ioc t T ×ˢ C := fun h => hw h.2
  simp [read,timeWindow,star,hw,hh]

theorem field_pull (ha : α ≤ 2) (R : Restriction P F t T C Θ)
    (eq : ∀ᵐ w ∂P.restrict C, μm (Θ w) = μp w)
    (hb : BoundedMultiplier F t T α bm) (eb : sameMultiplier P C Θ t T bm bp)
    (det : Determined P t T V) (rule : RestrictedRule P F C Θ t T α (operatorAt P t T V))
    (h : Evolution A L P F t T V S μm bm um Ym) :
    Equation (stages A L) V P t T (init A L t (C.indicator μp)) bp (star t T C Θ um) := by
  obtain ⟨M,hM,hf⟩ := h.field
  have mc := F.le t _ R.event
  let K := (stages A L).vector T
  have fut := restricts_of_rule ha rule (whole_bound (stages A L) T) hb um h.energy
  have e := (operator_respects P t T V _ _ (drive_star mc eb K um)).trans fut
  have hM' := evaluate det (onPlane_asField _) hM
  filter_upwards [e,R.pull_ae hM',R.pull_ae hf,(ae_restrict_iff' mc).mp eq] with w hw h1 h2 h3
  by_cases hw' : w ∈ C
  · rw [indicator_of_mem hw',h1 hw'] at hw
    filter_upwards [h2 hw'] with p hp
    rw [clip_star,indicator_of_mem hw',hw,hp]
    simp only [init,indicator_of_mem hw',h3 hw']
  rw [indicator_of_notMem hw'] at hw
  have zero : ⇑(0 : Conv.Space) =ᵐ[Clock.spaceTime T] 0 :=
    (Lp.coeFn_zero ℝ 2 (volume : Measure Plane)).filter_mono
      (ae_mono (LinearInputs16.time_le T))
  filter_upwards [zero] with p hp
  rw [clip_star,indicator_of_notMem hw',hw,hp]
  simp [init,hw',Flow.seed]

theorem mass_pull (ha : α ≤ 2) (R : Restriction P F t T C Θ)
    (eq : ∀ᵐ w ∂P.restrict C, μm (Θ w) = μp w)
    (hb : BoundedMultiplier F t T α bm) (eb : sameMultiplier P C Θ t T bm bp)
    (det : Determined P t T S) (rule : RestrictedRule P F C Θ t T α (operatorAt P t T S))
    (h : Evolution A L P F t T V S μm bm um Ym) (s : ℝ≥0) (hs : s ∈ Icc t T) :
    ∀ᵐ w ∂P.restrict C, Ym s (Θ w) = massStart A L t s μp w +
      operatorAt P t T S (drive (mass A L s) bp (star t T C Θ um)) w := by
  obtain ⟨N,hN,hn⟩ := h.test s hs
  have mc := F.le t _ R.event
  have hk : KernelBound (mass A L s) :=
    (stages A L).scalar_bound (active A L s) s
  have fut := restricts_of_rule ha rule hk hb um h.energy
  have e := (operator_respects P t T S _ _ (drive_star mc eb (mass A L s) um)).trans fut
  have hN' := evaluate det (onPlane_asField _) hN
  filter_upwards [ae_restrict_mem mc,eq,ae_restrict_of_ae e,(transport R).pull hn,
    (transport R).pull hN'] with w hw hi he hx hy
  rw [indicator_of_mem hw,hy] at he
  rw [hx,he]
  simp only [massStart,hi]

theorem both (ha : α ≤ 2)
    (d : Inputs P F C Cm Θ t T α μm μp bm bp Ym Yp Mm Mp)
    (dv : Determined P t T V) (ds : Determined P t T S)
    (rv : RestrictedRule P F C Θ t T α (operatorAt P t T V))
    (rs : RestrictedRule P F C Θ t T α (operatorAt P t T S))
    (iv : RestrictedRule P F C id t T α (operatorAt P t T V))
    (is' : RestrictedRule P F C id t T α (operatorAt P t T S))
    (uniq : ∀ u v, good P F t T u → good P F t T v →
      Equation (stages A L) V P t T (init A L t (C.indicator μp)) bp u →
      Equation (stages A L) V P t T (init A L t (C.indicator μp)) bp v →
      ∀ᵐ w ∂P, read u w =ᵐ[strip t T] read v w)
    (hm : Evolution A L P F t T V S μm bm um Ym)
    (hp : Evolution A L P F t T V S μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have hc := d.R.event
  have tr := transport d.R
  have hI := restrict_id (T:=T) P hc
  have hμ : ∀ᵐ w ∂P.restrict C, μp (id w) = μp w := ae_of_all _ fun _ => rfl
  have hbp : sameMultiplier P C id t T bp bp :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
  have hbm := sameMultiplier_prod d.mult
  have result := uniq _ _
    (star_good tr hc (fun s hs => d.R.past s hs.1 hs.2) hm.energy)
    (star_good (transport hI) hc (causal_id hc) hp.energy)
    (field_pull ha d.R d.start d.bmo hbm dv rv hm)
    (field_pull ha hI hμ d.bpo hbp dv iv hp)
  refine success_pullback_fixed tr (F.le t _ hc) d.maps d.ht d.ym d.yp d.mm d.mp ?_ d.em
  intro s hs
  have k := mass_pull ha d.R d.start d.bmo hbm ds rs hm s hs
  have r := mass_pull ha hI hμ d.bpo hbp ds is' hp s hs
  have e : equalOn P t T (drive (mass A L s) bp (star t T C Θ um))
      (drive (mass A L s) bp (star t T C id up)) := by
    filter_upwards [result] with w hw
    filter_upwards [hw] with p hq
    simp only [drive,hq]
  filter_upwards [k,r,ae_restrict_of_ae (operator_respects P t T S _ _ e)] with w hw hw' eq
  exact hw.trans ((congrArg (_ + ·) eq).trans hw'.symm)

end SHEUnified.Group19.Killed.Full
end
