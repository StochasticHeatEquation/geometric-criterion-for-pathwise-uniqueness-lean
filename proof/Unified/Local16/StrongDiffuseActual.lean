import Unified.Local16.StrongFusionActual

/- Both branches at every deterministic cut, with no support restriction
on the law of the current state. The conditional graph gives an actual
G23 weak realization by the deterministic law of the same family. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance DiffuseActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot SheTheorem
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas
  path path_meas path_agrees)
open Group17.StableArray (fullArray fullArray_meas_filtered futureArray Sheet Address
  boxValue startQ stopQ asWindow exists_box)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {u : Paths.Field Ω}
    {X : Paths.Process Ω} {d : Driver P F a} {ξ : Ω → State} {Z : Ω → Cad}

open Shift (conditioned conditioned_ae)

omit [IsProbabilityMeasure P] in
theorem Comparison.congr {E : Type*} [MeasurableSpace E] {ρ : Measure E} {f : Reader E}
    {N M : Ω → E} {b : Fixed a} (x : Comparison P ξ N Z b γ ρ f)
    (he : N =ᵐ[P] M) : Comparison P ξ M Z b γ ρ f := by
  refine ⟨(Measure.map_congr he).symm.trans x.1,fun T s μ => ?_⟩
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (x.2 T s μ)
  filter_upwards [he] with z hz
  rw [hz]

theorem white_price {b : Fixed 2} (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (T : ℝ≥0) (s : Schedule b γ T) (ν μ : State) :
    (∫⁻ a, readCost T (f (μ,a)) (f (ν,a)) ∂ρ) ≤ Price s μ ν := by
  obtain ⟨S,hc,W,Y,v,y⟩ := white_source b h μ
  have hm := white_meas W
  have hr := (white_original (b:=b) y hf).2
  have hx := readable_of_path (d:=.white W) (b:=b) y
  have hz : Measurable (fun w => f (μ,whiteRecord W w)) :=
    hf.measurable.comp (measurable_const.prodMk hm)
  have he := white_compare h hf hx (walsh_deterministic_probe (b:=b) y) hz
    (density_congr y.data.leftDensity hr)
  exact reference_cost hf.measurable hm he s ν

theorem marked_price {b : Fixed δ.val} (h : RootAux.Admissible δ.val γ)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    (T : ℝ≥0) (s : Schedule b γ T) (ν μ : State) :
    (∫⁻ a, readCost T (f (μ,a)) (f (ν,a)) ∂ρ) ≤ Price s μ ν := by
  obtain ⟨S,hc,D,Y,v,y⟩ := marked_source δ b h μ
  have hm := fullArray_meas_filtered D .all
  have hr := (marked_original_map (b:=b) y hf).2
  have hx := readable_of_path (d:=.marked D) (b:=b) y
  have hz : Measurable (fun w => f (μ,fullArray D .all w)) :=
    hf.measurable.comp (measurable_const.prodMk hm)
  have he := marked_compare h hf hx (jump_deterministic_probe (b:=b) y) hz
    (density_congr y.data.leftDensity hr)
  exact reference_cost hf.measurable hm he s ν

theorem white_after_events {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (r : ℝ≥0) :
    let V := Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)
    OnEvents P (Shift.filtration (τ:=fun _ => r) (at_stop F r)) (X r) (whiteRecord V)
      (tail r ∘ path μ X) b γ ρ f := by
  have h : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,x.range.1,x.range.2⟩
  have z := white_evolution (b:=b) x r
  have hx := moved_readable (b:=b) (d:=.white W) x r
  have ht := (meas_tail r).comp (path_meas x.data)
  intro V B hb hp
  have hy := (z.condition hb hp).data
  have ht' : Measurable (fun w : B => tail r (path μ X w.val)) :=
    ht.comp measurable_subtypeVal
  refine white_compare h hf (hx.condition hb hp)
    ((white_probes (b:=b) x r).condition hb hp) ht' (density_congr hy.leftDensity ?_)
  filter_upwards [conditioned_ae hb hp (path_agrees x.data)] with w hw t using hw (r+t)

theorem marked_after_events {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) (r : ℝ≥0) :
    let J := Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)
    OnEvents P (Shift.filtration (τ:=fun _ => r) (at_stop F r)) (X r) (fullArray J .all)
      (tail r ∘ path μ X) b γ ρ f := by
  have h : RootAux.Admissible δ.val γ :=
    ⟨δ.property.1,δ.property.2.le,x.range.1,x.range.2⟩
  have z := marked_evolution (b:=b) x r
  have hx := moved_readable (b:=b) (d:=.marked D) x r
  have ht := (meas_tail r).comp (path_meas x.data)
  intro J B hb hp
  have hy := (z.condition hb hp).data
  have ht' : Measurable (fun w : B => tail r (path μ X w.val)) :=
    ht.comp measurable_subtypeVal
  refine Comparison.congr (marked_compare h hf (hx.condition hb hp)
    ((marked_probes (b:=b) x r).condition hb hp) ht' (density_congr hy.leftDensity ?_))
    (marked_condition_array J hb hp)
  filter_upwards [conditioned_ae hb hp (path_agrees x.data)] with w hw t using hw (r+t)

theorem white_weak_after {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (r : ℝ≥0) :
    WeakAfter P (path μ X) (futureWhite W r) r (Swapped (WhiteLaw.{0} b.regular γ)) := by
  have h : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,x.range.1,x.range.2⟩
  let V := Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)
  exact after_events (by norm_num : (0:ℝ) < 2) le_rfl hf.measurable (path_meas x.data)
    (white_meas V) r (moved_readable (d:=.white W) (b:=b) x r).past
    ((path_agrees x.data).mono fun _ hw => hw r) (white_record_shift W r)
    ((white_cut_marginals (b:=b) x r).mono fun _ h => h.1) (white_price h hf)
    (white_after_events (b:=b) x hf r) hf.law

theorem marked_weak_after {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) (r : ℝ≥0) :
    WeakAfter P (path μ X) (futureArray D r) r
      (Swapped (MarkedLaw.{0} (α:=δ) b.regular γ)) := by
  have h : RootAux.Admissible δ.val γ :=
    ⟨δ.property.1,δ.property.2.le,x.range.1,x.range.2⟩
  let J := Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)
  exact after_events (zero_lt_one.trans δ.property.1) δ.property.2.le hf.measurable
    (path_meas x.data) (fullArray_meas_filtered J .all) r
    (moved_readable (d:=.marked D) (b:=b) x r).past ((path_agrees x.data).mono fun _ hw => hw r)
    (marked_record_shift D r) ((marked_cut_marginals (b:=b) x r).mono fun _ h => h.1)
    (marked_price h hf) (marked_after_events (b:=b) x hf r) hf.law

end Unified.Local16.Strong

#check @Unified.Local16.Strong.Comparison.congr
#print axioms Unified.Local16.Strong.Comparison.congr
#check @Unified.Local16.Strong.white_price
#print axioms Unified.Local16.Strong.white_price
#check @Unified.Local16.Strong.marked_price
#print axioms Unified.Local16.Strong.marked_price
#check @Unified.Local16.Strong.white_after_events
#print axioms Unified.Local16.Strong.white_after_events
#check @Unified.Local16.Strong.marked_after_events
#print axioms Unified.Local16.Strong.marked_after_events
#check @Unified.Local16.Strong.white_weak_after
#print axioms Unified.Local16.Strong.white_weak_after
#check @Unified.Local16.Strong.marked_weak_after
#print axioms Unified.Local16.Strong.marked_weak_after
