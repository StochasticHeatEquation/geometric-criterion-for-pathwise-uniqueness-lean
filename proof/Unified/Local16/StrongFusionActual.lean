import Unified.Local16.StrongEventsActual

/- Compare an actual solution with random start to deterministic reference
solutions by projection from Couple's existing legitimate common driver.
Only the reference sample space carries the standard Borel core. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance FusionActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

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

open scoped Unified.Conv

theorem readable_of_path {b : Fixed a} (x : SchemePath d b.scheme γ μ X u) :
    Readable P F (fun _ => μ) u :=
  ⟨measurable_const,(path_equation x).2.1.predictable,(window_of_path x).finite,
    fun T => (Conv.RootPath.field_integrable (path_equation x).2.1).mono fun _ h => h T⟩

theorem walsh_deterministic_probe {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) : WalshProbe W b γ (fun _ => μ) u := by
  intro T G
  have q : WhiteEquation W b.scheme γ μ X u := ⟨x.data,x.equation⟩
  obtain ⟨M,j,_⟩ := Conv.RootPath.white_mild q T
  have hs := j.scalarize (Conv.test G)
  rw [Conv.integrand_pair] at hs
  obtain ⟨p,l,he⟩ := hs
  refine ⟨p,l,?_⟩
  filter_upwards [he,Conv.RootPath.white_pair q j G] with w hw hh
  rw [obsErr,hh,inner_add_right,Conv.init_pair,hw T]
  exact add_sub_cancel_left (Gaussian.pair μ (G.start T)) _

theorem jump_deterministic_probe {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) : JumpProbe D b γ (fun _ => μ) u := by
  intro T G
  have q : MarkedEquation D b.scheme γ μ X u := ⟨x.data,x.equation⟩
  obtain ⟨M,j,_⟩ := Conv.RootPath.marked_mild q T
  have hs := j.scalarize (Conv.integrand_pred (amplitude_pred b.scheme γ x.data.predictable) T 1)
    MeasurableSet.univ (Conv.RootPath.stable_clock q T) (Conv.test G)
  rw [Conv.jump_field] at hs
  refine ⟨_,hs,?_⟩
  filter_upwards [Conv.RootPath.marked_pair q j G] with w hh
  rw [obsErr,hh,inner_add_right,Conv.init_pair]
  exact add_sub_cancel_left (Gaussian.pair μ (G.start T)) _

theorem marked_array_pull {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {p : Δ → Ω} {D : Stable.MarkedPRM δ P F} {J : Stable.MarkedPRM δ Q G}
    (mp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => D.count A (p z)) =ᵐ[Q] J.count A) :
    fullArray D .all ∘ p =ᵐ[Q] fullArray J .all := by
  have hb (i : Sheet .all) : ∀ᵐ w ∂Q,
      (fullArray D .all (p w)).1 i = (fullArray J .all w).1 i := by
    let t := stopQ i.val
    let s := startQ i.val
    have h := Couple.compensated_lift mp ha he
      (exists_box D s t i.val.2.1 i.val.2.2).choose_spec
    exact (h.unique (exists_box J s t i.val.2.1 i.val.2.2).choose_spec).mono fun _ hw => hw t
  have hc := ae_all_iff.mpr fun i : Address .all => he (asWindow δ i)
  filter_upwards [ae_all_iff.mpr hb,hc] with w h k
  exact Prod.ext (funext h) (funext fun i => congrArg (fun n : ℕ => (n:ℝ)) (k i))

theorem white_compare {W : WhiteNoise P F} {b : Fixed 2}
    (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (hx : Readable P F ξ u) (hw : WalshProbe W b γ ξ u) (hZ : Measurable Z)
    (hr : Paths.RepresentsLeft P (fun t w => (Z w).val t) u) :
    Comparison P ξ (whiteRecord W) Z b γ ρ f := by
  suffices aux : ∀ μ : State, P.map (whiteRecord W) = ρ ∧
      ∀ T, ∀ s : Schedule b γ T,
      (∫⁻ w, readCost T (Z w) (f (μ,whiteRecord W w)) ∂P) ≤
        ∫⁻ w, Price s μ (ξ w) ∂P from
    ⟨(aux 0).1,fun T s μ => (aux μ).2 T s⟩
  intro μ
  obtain ⟨S,hc,V,Y,v,y⟩ := white_source b h μ
  obtain ⟨Γ,m',R,hR,hc',p,q,j⟩ := Couple.white_fiber W V hc
  have hw' := hw.pull (V:=j.commonWhite) j.left (j.left_past F S.ℱ) (fun _ => .refl _ _)
  have hl := walsh_window (hx.pull j.left (j.left_past F S.ℱ)) h.pos.le h.sub.le hw'
  have y' := white_pull (b:=b) (W:=V) (V:=j.commonWhite)
    j.right (j.right_past F S.ℱ) j.white_agree y
  obtain ⟨hm,hy⟩ := white_original (b:=b) y' hf
  have eq : whiteRecord W ∘ p =ᵐ[R] whiteRecord j.commonWhite := .refl _ _
  refine ⟨projected_noise j.left (white_meas W) eq hm,fun T s => ?_⟩
  exact projected_cost (d:=.white j.commonWhite) (b:=b) j.left
    (hx.past.mono (F.le 0) le_rfl) (white_meas W) hZ hf.measurable hr hl y' hy s

theorem marked_compare {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (h : RootAux.Admissible δ.val γ)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    (hx : Readable P F ξ u) (hw : JumpProbe D b γ ξ u) (hZ : Measurable Z)
    (hr : Paths.RepresentsLeft P (fun t w => (Z w).val t) u) :
    Comparison P ξ (fullArray D .all) Z b γ ρ f := by
  suffices aux : ∀ μ : State, P.map (fullArray D .all) = ρ ∧
      ∀ T, ∀ s : Schedule b γ T,
      (∫⁻ w, readCost T (Z w) (f (μ,fullArray D .all w)) ∂P) ≤
        ∫⁻ w, Price s μ (ξ w) ∂P from
    ⟨(aux 0).1,fun T s μ => (aux μ).2 T s⟩
  intro μ
  obtain ⟨S,hc,V,Y,v,y⟩ := marked_source δ b h μ
  obtain ⟨Γ,m',R,hR,hc',p,q,j⟩ := Couple.jump_fiber D V hc
  have hw' := hw.pull (J:=j.commonJump) j.left (j.left_past F S.ℱ) (fun _ => .refl _ _)
  have hl := jump_window (hx.pull j.left (j.left_past F S.ℱ)) h.pos.le h.sub.le hw'
  have y' := marked_pull (b:=b) (D:=V) (E:=j.commonJump)
    j.right (j.right_past F S.ℱ) j.jump_agree y
  obtain ⟨hm,hy⟩ := marked_original_map (b:=b) y' hf
  have eq := marked_array_pull (D:=D) (J:=j.commonJump) j.left (j.left_past F S.ℱ)
    (fun _ => .refl _ _)
  refine ⟨projected_noise j.left (fullArray_meas_filtered D .all) eq hm,fun T s => ?_⟩
  refine projected_cost (d:=.marked j.commonJump) (b:=b) j.left
    (hx.past.mono (F.le 0) le_rfl) (fullArray_meas_filtered D .all) hZ hf.measurable hr hl y' ?_ s
  filter_upwards [eq,hy] with z hz he t
  exact (congrArg (fun a => (f (μ,a)).val t) hz).trans (he t)

end Unified.Local16.Strong

#check @Unified.Local16.Strong.readable_of_path
#print axioms Unified.Local16.Strong.readable_of_path
#check @Unified.Local16.Strong.walsh_deterministic_probe
#print axioms Unified.Local16.Strong.walsh_deterministic_probe
#check @Unified.Local16.Strong.jump_deterministic_probe
#print axioms Unified.Local16.Strong.jump_deterministic_probe
#check @Unified.Local16.Strong.marked_array_pull
#print axioms Unified.Local16.Strong.marked_array_pull
#check @Unified.Local16.Strong.white_compare
#print axioms Unified.Local16.Strong.white_compare
#check @Unified.Local16.Strong.marked_compare
#print axioms Unified.Local16.Strong.marked_compare
