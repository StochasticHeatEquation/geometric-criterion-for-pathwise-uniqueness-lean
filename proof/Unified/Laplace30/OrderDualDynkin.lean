import Unified.Laplace30.OrderPaid

/-! Direct dual Dynkin formula on the canonical nonexplosive chain.
Variation between marks and the predictable loss cancel after averaging. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open Unified.Theory14 Unified.Theory14.Dual Unified.Theory14.Source.Lift SHEUnified.R3
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
open Theory13 (slab action)
open Theory13.DC30 (dualSize forwardSize field_bound)
set_option maxHeartbeats 420000

variable {D : Finset ℤ} {L : Model D} {x : Profile} {T : ℝ≥0}
    {ξ γ : ℝ} {V W : Family L} {f : Start D}

def act (L : Model D) (x : Profile) (w : Profile) :=
  action D L.l L.α L.e (Theory13.truncated L.κ L.ε) x w

theorem act_estimate (hξ : 0 < ξ) (ha' : L.α ≤ 2) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (hr : Theory13.DC30.Represents L.κ ξ γ L.α)
    (hx : x ∈ cone D) (z : Profile) (hz : z ∈ cone D) :
    ‖act L x z‖ ≤ dualSize D z * forwardSize D L.l ξ γ L.α x := by
  have ha := (zero_lt_one.trans L.hα).le
  have hg0 := (div_nonneg zero_le_one ha).trans hg
  rw [mul_comm]
  exact Theory13.DC30.rate_action_bound (x:=x) (w:=z)
    L.hl ha ha' hξ hg0 hu.le L.binary (C:=Theory13.truncated L.κ L.ε)
    (fun j hj => Theory13.DC30.trunc_le (ε:=L.ε) hr (hx j hj)) hx hz

theorem action_l1 (hξ : 0 < ξ) (ha' : L.α ≤ 2) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (hr : Theory13.DC30.Represents L.κ ξ γ L.α)
    (h : Strong L V W) (f : Start D) (hx : x ∈ cone D) (T : ℝ≥0) :
    Integrable (fun z : ℝ × Space L => act L x (dualPath L f V z.1 z.2))
      ((slab 0 T).prod (Q L)) := by
  have hm' : Measurable (act L x) := by
    unfold act Theory13.action Theory13.laplace
    fun_prop
  exact field_bound (P:=Q L) (X:=dualPath L f V) (T:=(T:ℝ)) (f:=dualSize D) (D:=D) (B:=act L x) (c:=forwardSize D L.l ξ γ L.α x)
    (dual_law h f T) (dual_moment h f T) hm' (act_estimate hξ ha' hg hu hr hx)

theorem post_int (h : Strong L V W) (f : Start D) (hx : x ∈ cone D) (T : ℝ≥0) :
    Integrable (fun ω => Theory13.laplace D L.l x (V f (T,ω))) (Q L) := by
  have hm : Measurable (fun w => Theory13.laplace D L.l x w) := by
    unfold Theory13.laplace; fun_prop
  refine Integrable.of_bound (hm.comp
    ((h.adapted f T).mono (Filtration.le _ T) le_rfl)).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (show 0 ≤ Theory13.laplace D L.l x (V f (T,ω))
    from (exp_pos _).le)]
  exact Theory13.DC30.laplace_le_one L.hl hx (fun i _ => (h.nonnegative f _ i).1)

theorem debit_int (h : Strong L V W) (f : Start D) (hx : x ∈ cone D) (T : ℝ≥0)
    (ω : Space L) (i : ↥D) :
    Integrable (fun r => charge L x i (dualPath L f V r ω)) (slab 0 T) := by
  obtain ⟨b,hb⟩ := charge_bound L hx i
  have m := (dual_moment h f T).joint.comp (measurable_id.prodMk (measurable_const (a:=ω)))
  exact Integrable.of_bound ((charge_meas L x i).comp m).aestronglyMeasurable b
    (ae_of_all _ fun _ => hb _ (fun j _ => (h.nonnegative f _ j).1))

abbrev driving (L : Model D) := driver (projection D (endless L))

theorem action_path {ξ γ : ℝ} (hr : Theory13.DC30.Represents L.κ ξ γ L.α)
    (h : Strong L V W) (f : Start D) (hx : x ∈ cone D)
    (hi : Integrable (fun z : ℝ × Space L => act L x (dualPath L f V z.1 z.2))
      ((slab 0 T).prod (Q L))) :
    ∀ᵐ ω ∂Q L,
      (∫ r in Ioc (0:ℝ) (T:ℝ), act L x (dualPath L f V r ω)) =
      (Theory13.laplace D L.l x (V f (T,ω)) - Theory13.laplace D L.l x (V f (0,ω))) +
      (∑ i : ↥D, paid L (driving L) (W f) T x i ω) -
        ∑ i : ↥D, due L (W f) T x i ω := by
  have c := (canonical_common_driver L).2.2.2.2
  filter_upwards [h.paths,actual_records c h,hi.prod_left_ae,
    ae_all_iff.mpr (due_post h f x T)] with ω hw recA ia he
  let S := slab 0 T
  let G := fun r => dualPath L f V r ω
  have hc (i : ↥D) : Integrable (fun r => charge L x i (G r)) S := debit_int h f hx T ω i
  have it : Integrable (fun r => ∑ i : ↥D, charge L x i (G r)) S :=
    integrable_finsetSum _ fun i _ => hc i
  have id : Integrable (fun r => flowRate L x (G r)) S := by
    simp_rw [flow_action L hr hx]
    exact ia.add it
  let A := fun i => (actualList L (driving L) (W f) i T ω).toFinset
  have ra (i : ↥D) (p : Raw) : p ∈ A i ↔
      (i.val,p) ∈ acceptedMarks L (driving L) (W f) ω ∧ p.1 ≤ T :=
    List.mem_toFinset.trans ((recA f i T).2 p)
  have eq := jump_identity (hw.1 f) x ra id
  rw [intervalIntegral.integral_of_le T.coe_nonneg] at eq
  have total : (∫ r, flowRate L x (G r) ∂S) =
      (∫ r, act L x (G r) ∂S) + ∑ i : ↥D, due L (W f) T x i ω := by
    simp_rw [flow_action L hr hx]
    change (∫ r, act L x (G r) + ∑ i : ↥D, charge L x i (G r) ∂S) = _
    have ia' : Integrable (fun r => act L x (G r)) S := ia
    rw [integral_add ia' it,integral_finsetSum _ (fun i _ => hc i)]
    exact congrArg ((∫ r, act L x (G r) ∂S) + ·)
      (Finset.sum_congr rfl fun i _ => (he i).symm)
  exact eq_sub_of_add_eq (total.symm.trans eq)

theorem action_zero (hξ : 0 < ξ) (ha' : L.α ≤ 2) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (hr : Theory13.DC30.Represents L.κ ξ γ L.α)
    (h : Strong L V W) (f : Start D) (hx : x ∈ cone D) (T : ℝ≥0) :
    (∫ r in Ioc (0:ℝ) (T:ℝ), ∫ ω, act L x (dualPath L f V r ω) ∂Q L) =
      (∫ ω, Theory13.laplace D L.l x (V f (T,ω)) ∂Q L) -
        ∫ ω, Theory13.laplace D L.l x (V f (0,ω)) ∂Q L := by
  have c := (canonical_common_driver L).2.2.2.2
  have hi := action_l1 hξ ha' hg hu hr h f hx T
  have hj := fun i => jump_compensation c h f T hx i
  have hp := integrable_finsetSum (Finset.univ : Finset ↥D) fun i _ => (hj i).1
  have hd := integrable_finsetSum (Finset.univ : Finset ↥D) fun i _ => (hj i).2.1
  have hT := post_int h f hx T
  have h0 := post_int h f hx 0
  have hu : Integrable (fun ω => Theory13.laplace D L.l x (V f (T,ω)) -
      Theory13.laplace D L.l x (V f (0,ω))) (Q L) := hT.sub h0
  have hv : Integrable (fun ω => Theory13.laplace D L.l x (V f (T,ω)) -
      Theory13.laplace D L.l x (V f (0,ω)) + ∑ i : ↥D, paid L (driving L) (W f) T x i ω)
      (Q L) := hu.add hp
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  rw [integral_congr_ae (action_path hr h f hx hi),integral_sub hv hd]
  unfold driving
  rw [integral_add hu hp,integral_sub hT h0,
    integral_finsetSum _ (fun i _ => (hj i).1),integral_finsetSum _ (fun i _ => (hj i).2.1)]
  simp_rw [fun i => (hj i).2.2]
  exact add_sub_cancel_right _ _

/-- Dual Dynkin, with no local martingale certificate. It holds for
every strong family built from the canonical completed Poisson law. -/
theorem dual_dynamics (hξ : 0 < ξ) (ha' : L.α ≤ 2) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (hκ : Represents L.κ ξ L.α γ) (T : ℝ≥0) (f : Start D) :
    DualDynkin L T f := by
  have hr : Theory13.DC30.Represents L.κ ξ γ L.α := fun r hn =>
    ⟨(hκ.identity r hn).1,(hκ.identity r hn).2.symm⟩
  intro V W h x hx s t h0 hst ht
  let G := fun r => ∫ ω, act L x (dualPath L f V r ω) ∂Q L
  have eq (u : ℝ) (hu' : 0 ≤ u) : (∫ r in Ioc (0:ℝ) u, G r) =
      (∫ ω, Theory13.laplace D L.l x (dualPath L f V u ω) ∂Q L) -
      ∫ ω, Theory13.laplace D L.l x (dualPath L f V 0 ω) ∂Q L := by
    have e := action_zero hξ ha' hg hu hr h f hx u.toNNReal
    rw [Real.coe_toNNReal _ hu'] at e
    simpa only [G,dualPath,Real.toNNReal_zero] using e
  have hi : IntegrableOn G (Ioc 0 (T:ℝ)) := (action_l1 hξ ha' hg hu hr h f hx T).integral_prod_left
  have h1 := hi.mono_set (Ioc_subset_Ioc le_rfl (hst.trans ht))
  have h2 := hi.mono_set (Ioc_subset_Ioc h0 ht)
  have add : (∫ r in Ioc (0:ℝ) s, G r) + (∫ r in Ioc s t, G r) =
      ∫ r in Ioc (0:ℝ) t, G r := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2,
      Ioc_union_Ioc_eq_Ioc h0 hst]
  rw [eq s h0,eq t (h0.trans hst)] at add
  change (∫ r in Ioc s t, G r) = _
  linarith only [add]

end Unified.Laplace30.DualOrder.Lattice
