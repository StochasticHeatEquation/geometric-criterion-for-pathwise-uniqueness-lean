import G19Dirichlet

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

variable {θ : C → Ω} {L : List (ℝ≥0 × Segment)}

/-- The map is defined only on the positive event. All pullback hypotheses
are on this event. Each multiplier and mass version is specified on the
original filtered space. No comparison of the killed masses is an input. -/
structure OnEvent (P : Measure Ω) (F : Filtration ℝ≥0 m) (C Cm : Set Ω) (θ : C → Ω)
    (t T : ℝ≥0) (α : ℝ) (μm μp : Start Ω) (bm bp : Field Ω)
    (Ym Yp Mm Mp : Process Ω) : Prop where
  R : RestrictedMap P F t T C θ
  minus_event : MeasurableSet[F t] Cm
  maps : ∀ x, θ x ∈ Cm
  ht : t ≤ T
  meas_m : Measurable[F t] μm
  meas_p : Measurable[F t] μp
  start : ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω), μm (θ x) = μp x.val
  bmo : BoundedMultiplier F t T α bm
  bpo : BoundedMultiplier F t T α bp
  nnm : ∀ s ∈ Ioc t T, ∀ w y, 0 ≤ bm s w y
  nnp : ∀ s ∈ Ioc t T, ∀ w y, 0 ≤ bp s w y
  mult : ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω), read bm (θ x) =ᵐ[strip t T] read bp x.val
  ym : Right P t T Ym
  yp : Right P t T Yp
  mm : Right P t T Mm
  mp : Right P t T Mp
  em : ∀ s ∈ Icc t T, ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω), Mm s (θ x) = Mp s x.val

theorem OnEvent.inputs (d : OnEvent P F C Cm θ t T α μm μp bm bp Ym Yp Mm Mp) :
    Inputs P F C Cm (total θ) t T α μm μp bm bp Ym Yp Mm Mp := by
  have hc := F.le t _ d.R.event
  refine ⟨d.R.extend,d.minus_event,?_,d.ht,d.meas_m,d.meas_p,?_,d.bmo,d.bpo,d.nnm,d.nnp,?_,
    d.ym,d.yp,d.mm,d.mp,?_⟩
  · intro w hw
    exact (total_on θ ⟨w,hw⟩).symm ▸ d.maps ⟨w,hw⟩
  · exact (ae_restrict_iff' hc).mpr (d.R.transfer (G:=fun x y => μm y = μp x) d.start)
  · have p : Tail.Pred F bm := d.bmo.pred_b
    have q : Tail.Pred F bp := d.bpo.pred_b
    have me : MeasurableSet {z : Ω × Plane | read bm (total θ z.1) z.2 = read bp z.1 z.2} :=
      measurableSet_eq_fun (p.meas.comp ((d.R.extend.meas.comp measurable_fst).prodMk measurable_snd))
        q.meas
    exact (Measure.ae_prod_iff_ae_ae me).mpr ((ae_restrict_iff' hc).mpr
      (d.R.transfer (G:=fun x y => read bm y =ᵐ[strip t T] read bp x) d.mult))
  intro s hs
  exact (ae_restrict_iff' hc).mpr (d.R.transfer (G:=fun x y => Mm s y = Mp s x) (d.em s hs))

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] {a : Stable.Index}

/-- The original success event for a finite sequence of restarted Dirichlet
mild evolutions. The conclusion even permits arbitrary threshold functions. -/
theorem killed_success_white {W : WhiteNoise P F} {c : HilbertBasis ι ℝ ℝ}
    (d : OnEvent P F C Cm θ t T 2 μm μp bm bp Ym Yp Mm Mp)
    (noise : ∀ (s r : ℝ≥0), t ≤ s → s ≤ r → r ≤ T → ∀ B : SpatialCell,
      ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω),
        W.value (B.rectangle s r) x.val = W.value (B.rectangle s r) (θ x))
    (hm : Restarted P F (whiteGraph W Conv.basis) (whiteGraph W c) T bm Xm t A L μm)
    (hp : Restarted P F (whiteGraph W Conv.basis) (whiteGraph W c) T bp Xp t A L μp)
    (ym : MassVersion P t T Xm Ym) (yp : MassVersion P t T Xp Yp) :
    ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω), ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (θ x) = flag C Yp Mp t T f g x.val := by
  have hw : SameWhite W t T C (total θ) := fun s r hs hsr hr B =>
    d.R.transfer (G:=fun x y => W.value (B.rectangle s r) x = W.value (B.rectangle s r) y)
      (noise s r hs hsr hr B)
  exact flag_on_domain d.R (white_restart d.inputs hw
    (hm.evolves (white_prior W) d.bmo) (hp.evolves (white_prior W) d.bpo) ym yp)

/-- The full stable marked noise, with no variance cap or moment of the
initial masses. The endpoint read at T is included separately from the
countable dense family used for the simultaneous event. -/
theorem killed_success_marked {D : Stable.MarkedPRM a P F} {c : HilbertBasis ι ℝ ℝ}
    (d : OnEvent P F C Cm θ t T a.val μm μp bm bp Ym Yp Mm Mp)
    (noise : ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω),
      (D.N x.val).restrict (region t T) = (D.N (θ x)).restrict (region t T))
    (hm : Restarted P F (markedGraph D Conv.basis) (markedGraph D c) T bm Xm t A L μm)
    (hp : Restarted P F (markedGraph D Conv.basis) (markedGraph D c) T bp Xp t A L μp)
    (ym : MassVersion P t T Xm Ym) (yp : MassVersion P t T Xp Yp) :
    ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω), ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (θ x) = flag C Yp Mp t T f g x.val := by
  have hd : SameMarks D t T C (total θ) :=
    d.R.transfer (G:=fun x y => (D.N x).restrict (region t T) = (D.N y).restrict (region t T)) noise
  exact flag_on_domain d.R (mark_restart d.inputs hd
    (hm.evolves (marked_prior D) d.bmo) (hp.evolves (marked_prior D) d.bpo) ym yp)

end SHEUnified.Group19.Killed.Full
end
