import G19NativeSuccess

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


/-- The vector equation against an actual stochastic integral. In particular
no property of the default branch of pickValue enters the uniqueness input. -/
def Solves (J : Plan) (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (V : Graph Ω (H t T)) (μ : Start Ω) (b u : Field Ω) : Prop :=
  good P F t T u ∧
  ∃ M, V (asField (drive (J.row.vector t T) b u)) M ∧
    ∀ᵐ w ∂P, ∀ᵐ p ∂strip t T, read u w p = J.seed t (μ w) p + M T w p

def UniqueAt (J : Plan) (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (V : Graph Ω (H t T)) (μ : Start Ω) (b : Field Ω) : Prop :=
  ∀ u v, Solves J P F t T V μ b u → Solves J P F t T V μ b v →
    ∀ᵐ w ∂P, read u w =ᵐ[strip t T] read v w

def Witnessed (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (α : ℝ) (V : Graph Ω (H t T)) : Prop :=
  ∀ A, Tail.Pred F A → (∀ᵐ w ∂P, Tail.clock α t T A w ≠ ∞) → ∃ M, V A M

theorem solves_of_mild (ha : 1 < α ∧ α ≤ 2) (dv : Determined P t T V)
    (hv : Witnessed P F t T α V) (hb : BoundedMultiplier F t T α bp)
    (hu : Mild (J.native P t T V S) P F μp bp up Yp) :
    Solves J P F t T V μp bp up := by
  let d := drive (J.row.vector t T) bp up
  have pd : predInput F d := drive_pred (J.row.vector_bound t T) hb.pred_b hu.1.1
  have ld := drive_alpha ha.2 (J.row.vector_bound t T) hb hu.1
  obtain ⟨M,hM⟩ := hv (asField d) (asField_pred pd)
    (asField_clock (zero_lt_one.trans ha.1) pd ld)
  refine ⟨hu.1,M,hM,?_⟩
  filter_upwards [hu.2.1,evaluate dv (onPlane_asField d) hM] with w hw ew
  change ∀ᵐ p ∂strip t T,
    read up w p = J.seed t (μp w) p + (operatorAt P t T V d w) p at hw
  rwa [ew] at hw

theorem at_masked_start (ha : 1 < α ∧ α ≤ 2)
    (h : Data P F C Cm Θ t T J α μm μp bm bp Ym Yp Mm Mp)
    (dv : Determined P t T V) (ds : Determined P t T S)
    (ir : IntegralRules (J.native P t T V S) P F C Θ α)
    (ii : IntegralRules (J.native P t T V S) P F C id α)
    (hv : Witnessed P F t T α V)
    (uniq : UniqueAt J P F t T V (C.indicator μp) bp)
    (hm : NativeMild J P F t T V S μm bm um Ym)
    (hp : NativeMild J P F t T V S μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have bk := J.bounds t T (operatorAt P t T V) (operatorAt P t T S)
  have localUnique : FieldUnique (J.native P t T V S) P F (C.indicator μp) bp :=
    fun u v _ _ hu hv' => uniq u v (solves_of_mild ha dv hv h.bpo hu)
      (solves_of_mild ha dv hv h.bpo hv')
  exact killed_success_pullback (native_consistent J P t T V S)
    (transport h.R) h.R.event (fun s hs => h.R.past s hs.1 hs.2) h.maps h.ht
    h.start h.mult (future_of_rules ha.2 bk h.bmo ir) (future_of_rules ha.2 bk h.bpo ii)
    localUnique (hm.readout dv ds) (hp.readout dv ds) h.ym h.yp h.mm h.mp h.em

theorem flag_on_domain {θ : C → Ω} (R : RestrictedMap P F t T C θ)
    (eq : ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (DotIntegrals.Future.total θ w) = flag C Yp Mp t T f g w) :
    ∀ᵐ w : C ∂P.comap (Subtype.val : C → Ω), ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (θ w) = flag C Yp Mp t T f g w.val := by
  filter_upwards [(ae_restrict_iff_subtype (F.le t _ R.event)).mp eq] with w hw
  simpa only [DotIntegrals.Future.total_on] using hw

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι κ : Type*} [Countable ι] [Countable κ] {a : Stable.Index}
    {b : HilbertBasis ι ℝ (H t T)} {c : HilbertBasis κ ℝ ℝ}

theorem white_at {W : WhiteNoise P F}
    (h : Data P F C Cm Θ t T J 2 μm μp bm bp Ym Yp Mm Mp)
    (noise : SameWhite W t T C Θ)
    (uniq : UniqueAt J P F t T (whiteGraph W b t T) (C.indicator μp) bp)
    (hm : NativeMild J P F t T (whiteGraph W b t T) (whiteGraph W c t T) μm bm um Ym)
    (hp : NativeMild J P F t T (whiteGraph W b t T) (whiteGraph W c t T) μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have rid : Restriction P F t T C id := restrict_id P h.R.event
  have nid : SameWhite W t T C id :=
    fun _ _ _ _ _ _ => ae_of_all _ fun _ _ => rfl
  refine at_masked_start (by norm_num) h (white_det W b) (white_det W c)
    ⟨white_rule b h.R noise,white_rule c h.R noise⟩
    ⟨white_rule b rid nid,white_rule c rid nid⟩ ?_ uniq hm hp
  intro A p l
  obtain ⟨_,_,M,_,j,_,_⟩ := restricted_future_white rid nid b p l
  exact ⟨M,p,l,j⟩

theorem marked_at {D : Stable.MarkedPRM a P F}
    (h : Data P F C Cm Θ t T J a.val μm μp bm bp Ym Yp Mm Mp)
    (noise : SameMarks D t T C Θ)
    (uniq : UniqueAt J P F t T (markedGraph D b t T) (C.indicator μp) bp)
    (hm : NativeMild J P F t T (markedGraph D b t T) (markedGraph D c t T) μm bm um Ym)
    (hp : NativeMild J P F t T (markedGraph D b t T) (markedGraph D c t T) μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have rid : Restriction P F t T C id := restrict_id P h.R.event
  have nid : SameMarks D t T C id := ae_of_all _ fun _ _ => rfl
  refine at_masked_start ⟨a.property.1,a.property.2.le⟩ h (marked_det D b) (marked_det D c)
    ⟨marked_rule b h.R noise,marked_rule c h.R noise⟩
    ⟨marked_rule b rid nid,marked_rule c rid nid⟩ ?_ uniq hm hp
  intro A p l
  obtain ⟨_,_,M,_,j,_,_⟩ := restricted_future_jump rid nid b p l
  exact ⟨M,p,j⟩

end SHEUnified.Group19.Killed
end
