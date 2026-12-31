import G19NativeRule

open MeasureTheory Set Filter SheTheorem Unified
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section
namespace SHEUnified.Group19.Killed
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {J : Plan} {V : Graph Ω (H t T)} {S : Graph Ω ℝ}

def Plan.native (J : Plan) (P : Measure Ω) (t T : ℝ≥0)
    (V : Graph Ω (H t T)) (S : Graph Ω ℝ) : Dynamics Ω t T :=
  J.system t T (operatorAt P t T V) (operatorAt P t T S)

theorem native_consistent (J : Plan) (P : Measure Ω) (t T : ℝ≥0)
    (V : Graph Ω (H t T)) (S : Graph Ω ℝ) :
    Consistent (J.native P t T V S) P :=
  ⟨operator_respects P t T V,operator_respects P t T S⟩

/-- One mild field and its scalar tests against the true integral graphs.
The two signs need not share versions or a simultaneous exceptional set. -/
def NativeMild (J : Plan) (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (V : Graph Ω (H t T)) (S : Graph Ω ℝ) (μ : Start Ω)
    (b u : Field Ω) (Y : Process Ω) : Prop :=
  good P F t T u ∧
  (∃ M, V (asField (drive (J.row.vector t T) b u)) M ∧
    ∀ᵐ w ∂P, ∀ᵐ p ∂strip t T, read u w p = J.seed t (μ w) p + M T w p) ∧
  ∀ s ∈ Icc t T, ∃ N, S (asField (drive (J.mass s) b u)) N ∧
    ∀ᵐ w ∂P, Y s w = J.massSeed t s (μ w) + N T w

theorem NativeMild.readout (dv : Determined P t T V) (ds : Determined P t T S)
    (h : NativeMild J P F t T V S μm bm um Ym) :
    Mild (J.native P t T V S) P F μm bm um Ym := by
  obtain ⟨hu,⟨M,hM,he⟩,hs⟩ := h
  refine ⟨hu,?_,?_⟩
  · have hh := evaluate dv (onPlane_asField (drive (J.row.vector t T) bm um)) hM
    filter_upwards [hh,he] with w hw ew
    change ∀ᵐ p ∂strip t T, read um w p = J.seed t (μm w) p +
      (operatorAt P t T V (drive (J.row.vector t T) bm um) w) p
    rw [hw]
    exact ew
  · intro s hs'
    obtain ⟨N,hN,eq⟩ := hs s hs'
    have hh := evaluate ds (onPlane_asField (drive (J.mass s) bm um)) hN
    filter_upwards [hh,eq] with w hw ew
    exact ew.trans (congrArg (J.massSeed t s (μm w) + ·) hw.symm)

/-- Only the uniqueness part of the linear evolution is needed. -/
def DensityUnique (J : Plan) (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (V : Graph Ω (H t T)) (b : Field Ω) : Prop :=
  ∀ (μ : Start Ω), Measurable[F t] μ → ∀ u v : Field Ω,
    good P F t T u → good P F t T v →
    (∀ᵐ w ∂P, ∀ᵐ p ∂strip t T, read u w p = J.seed t (μ w) p +
      (operatorAt P t T V (drive (J.row.vector t T) b u) w) p) →
    (∀ᵐ w ∂P, ∀ᵐ p ∂strip t T, read v w p = J.seed t (μ w) p +
      (operatorAt P t T V (drive (J.row.vector t T) b v) w) p) →
    ∀ᵐ w ∂P, read u w =ᵐ[strip t T] read v w

structure Data (P : Measure Ω) (F : Filtration ℝ≥0 m) (C Cm : Set Ω) (Θ : Ω → Ω)
    (t T : ℝ≥0) (J : Plan) (α : ℝ)
    (μm μp : Start Ω) (bm bp : Field Ω) (Ym Yp Mm Mp : Process Ω) : Prop where
  R : Restriction P F t T C Θ
  minus_event : MeasurableSet[F t] Cm
  maps : MapsTo Θ C Cm
  ht : t ≤ T
  legal : J.legal t T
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

theorem success_native (ha : 1 < α ∧ α ≤ 2)
    (h : Data P F C Cm Θ t T J α μm μp bm bp Ym Yp Mm Mp)
    (dv : Determined P t T V) (ds : Determined P t T S)
    (ir : IntegralRules (J.native P t T V S) P F C Θ α)
    (ii : IntegralRules (J.native P t T V S) P F C id α)
    (uniq : DensityUnique J P F t T V bp)
    (hm : NativeMild J P F t T V S μm bm um Ym)
    (hp : NativeMild J P F t T V S μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  exact success_of_rules ha (J.bounds t T (operatorAt P t T V) (operatorAt P t T S)) (native_consistent J P t T V S)
    (transport h.R) h.R.event (fun s hs => h.R.past s hs.1 hs.2) h.maps h.ht h.meas_p
    h.start h.bmo h.bpo h.mult ir ii
    (fun μ e u v _ _ hu hv => uniq μ e u v hu.1 hv.1 hu.2.1 hv.2.1)
    (hm.readout dv ds) (hp.readout dv ds) h.ym h.yp h.mm h.mp h.em

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι κ : Type*} [Countable ι] [Countable κ] {a : Stable.Index}
    {b : HilbertBasis ι ℝ (H t T)} {c : HilbertBasis κ ℝ ℝ}

theorem white_success {W : WhiteNoise P F}
    (h : Data P F C Cm Θ t T J 2 μm μp bm bp Ym Yp Mm Mp)
    (noise : SameWhite W t T C Θ)
    (uniq : DensityUnique J P F t T (whiteGraph W b t T) bp)
    (hm : NativeMild J P F t T (whiteGraph W b t T) (whiteGraph W c t T) μm bm um Ym)
    (hp : NativeMild J P F t T (whiteGraph W b t T) (whiteGraph W c t T) μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have rid : Restriction P F t T C id := restrict_id P h.R.event
  have nid : SameWhite W t T C id :=
    fun _ _ _ _ _ _ => ae_of_all _ fun _ _ => rfl
  exact success_native (by norm_num) h (white_det W b) (white_det W c)
    ⟨white_rule b h.R noise,white_rule c h.R noise⟩
    ⟨white_rule b rid nid,white_rule c rid nid⟩ uniq hm hp

theorem marked_success {D : Stable.MarkedPRM a P F}
    (h : Data P F C Cm Θ t T J a.val μm μp bm bp Ym Yp Mm Mp)
    (noise : SameMarks D t T C Θ)
    (uniq : DensityUnique J P F t T (markedGraph D b t T) bp)
    (hm : NativeMild J P F t T (markedGraph D b t T) (markedGraph D c t T) μm bm um Ym)
    (hp : NativeMild J P F t T (markedGraph D b t T) (markedGraph D c t T) μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have rid : Restriction P F t T C id := restrict_id P h.R.event
  have nid : SameMarks D t T C id := ae_of_all _ fun _ _ => rfl
  exact success_native ⟨a.property.1,a.property.2.le⟩ h (marked_det D b) (marked_det D c)
    ⟨marked_rule b h.R noise,marked_rule c h.R noise⟩
    ⟨marked_rule b rid nid,marked_rule c rid nid⟩ uniq hm hp

end SHEUnified.Group19.Killed
end
