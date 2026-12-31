import Unified.Local16.StrongCausalActual
import Unified.Local16.StrongFuture

/- The future array at each deterministic real time is a single Borel
function of the original array. The exceptional set can depend on the
realization and on that time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Strong
open Couple Group17.StableArray
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell path path_agrees path_meas)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc cad_standard
local instance ShiftActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

universe w
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {γ : ℝ} {δ : Stable.Index} {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω}

omit [F.IsComplete P] [F.IsRightContinuous] [G.IsRightContinuous] in
theorem white_shift_transfer (W : WhiteNoise P F) (V : WhiteNoise Q G)
    (hc : Core Q) (s : ℝ≥0) {g : WhiteData → WhiteData} (hg : Measurable g)
    (he : futureWhite V s =ᵐ[Q] g ∘ whiteRecord V) :
    futureWhite W s =ᵐ[P] g ∘ whiteRecord W := by
  obtain ⟨Γ,m',R,hR,hc',p,q,j⟩ := white_fiber W V hc
  refine future_descend j.left j.right (white_meas W) (white_future W s).1 hg he ?_ ?_
  · have h := ae_all_iff.mpr fun i : Sheet .all =>
      j.white_agree ((cell i).rectangle (startQ i.val) (stopQ i.val))
    exact h.mono fun _ hw => funext fun i => congrArg (Real.sqrt 2 * ·) (hw i).symm
  · have h := ae_all_iff.mpr fun i : Sheet .all =>
      j.white_agree ((cell i).rectangle (s + startQ i.val) (s + stopQ i.val))
    exact h.mono fun _ hw => funext fun i => congrArg (Real.sqrt 2 * ·) (hw i).symm

theorem marked_shift_transfer (D : Stable.MarkedPRM δ P F) (J : Stable.MarkedPRM δ Q G)
    (hc : Core Q) (s : ℝ≥0) {g : MarkedData → MarkedData} (hg : Measurable g)
    (he : futureArray J s =ᵐ[Q] g ∘ fullArray J .all) :
    futureArray D s =ᵐ[P] g ∘ fullArray D .all := by
  obtain ⟨Γ,m',R,hR,hc',p,q,j⟩ := jump_fiber D J hc
  have hb (r t : ℝ≥0) (a b : ℝ) :
      ∀ᵐ w ∂R, boxValue D r t a b (p w) = boxValue J r t a b (q w) := by
    have u := compensated_lift (E:=j.commonJump) j.left (j.left_past F G)
      (fun _ => .refl _ _) (exists_box D r t a b).choose_spec
    have v := compensated_lift (E:=j.commonJump) j.right (j.right_past F G)
      j.jump_agree (exists_box J r t a b).choose_spec
    exact (u.unique v).mono fun _ h => h t
  refine future_descend j.left j.right (fullArray_meas_filtered D .all)
    (futureArray_meas_filtered D s) hg he ?_ ?_
  · have h1 := ae_all_iff.mpr (fun i : Sheet .all =>
      hb (startQ i.val) (stopQ i.val) i.val.2.1 i.val.2.2)
    have h2 := ae_all_iff.mpr (fun i : Address .all => j.jump_agree (asWindow δ i))
    filter_upwards [h1,h2] with w h k
    exact Prod.ext (funext h) (funext fun i => congrArg (fun n : ℕ => (n:ℝ)) (k i).symm)
  · have h1 := ae_all_iff.mpr (fun i : Sheet .all =>
      hb (s + startQ i.val) (s + stopQ i.val) i.val.2.1 i.val.2.2)
    have h2 := ae_all_iff.mpr (fun i : Address .all => j.jump_agree (shiftedWindow δ s i))
    filter_upwards [h1,h2] with w h k
    exact Prod.ext (funext h) (funext fun i => congrArg (fun n : ℕ => (n:ℝ)) (k i).symm)

theorem white_common_shift (b : Fixed 2) (h : RootAux.Admissible 2 γ) (s : ℝ≥0) :
    ∃ g : WhiteData → WhiteData, Measurable g ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
        futureWhite W s =ᵐ[P] g ∘ whiteRecord W := by
  obtain ⟨S,hc,V,Y,v,y⟩ := white_source b h 0
  obtain ⟨hm,g,hg,he⟩ := white_future V s
  refine ⟨g,hg,?_⟩
  intro Ω m P hp F hf hr W
  exact white_shift_transfer W V hc s hg he

theorem marked_common_shift (δ : Stable.Index) (b : Fixed δ.val)
    (h : RootAux.Admissible δ.val γ) (s : ℝ≥0) :
    ∃ g : MarkedData → MarkedData, Measurable g ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (D : Stable.MarkedPRM δ P F),
        futureArray D s =ᵐ[P] g ∘ fullArray D .all := by
  obtain ⟨S,hc,J,Y,v,y⟩ := marked_source δ b h 0
  obtain ⟨hm,g,hg,he⟩ := marked_future J s
  refine ⟨g,hg,?_⟩
  intro Ω m P hp F hf hr D
  exact marked_shift_transfer D J hc s hg he

theorem white_cut {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (s : ℝ≥0)
    {g : WhiteData → WhiteData} (hg : Measurable g)
    (he : futureWhite W s =ᵐ[P] g ∘ whiteRecord W) :
    WeakAfter P (path μ X) (futureWhite W s) s (Swapped (WhiteLaw.{0} b.regular γ)) ↔
    WeakAfter ρ (fun a => f (μ,a)) g s (Swapped (WhiteLaw.{0} b.regular γ)) := by
  obtain ⟨hp,hx⟩ := white_original (b:=b) x hf
  refine weak_after_canonical hp hf.measurable hg he ?_ s _
  filter_upwards [hx,path_agrees x.data] with w h h'
  exact Subtype.ext (funext fun t => (h t).trans (h' t).symm)

theorem marked_cut {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) (s : ℝ≥0)
    {g : MarkedData → MarkedData} (hg : Measurable g)
    (he : futureArray D s =ᵐ[P] g ∘ fullArray D .all) :
    WeakAfter P (path μ X) (futureArray D s) s (Swapped (MarkedLaw.{0} (α:=δ) b.regular γ)) ↔
    WeakAfter ρ (fun a => f (μ,a)) g s (Swapped (MarkedLaw.{0} (α:=δ) b.regular γ)) := by
  obtain ⟨hp,hx⟩ := marked_original_map (b:=b) x hf
  refine weak_after_canonical hp hf.measurable hg he ?_ s _
  filter_upwards [hx,path_agrees x.data] with w h h'
  exact Subtype.ext (funext fun t => (h t).trans (h' t).symm)

/-- The current state and the future noise separate before imposing
any conditional stochastic equation. -/
theorem white_cut_marginals {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (r : ℝ≥0) :
    let J := cutLaw P (path μ X) (futureWhite W r) r
    ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = P.map (futureWhite W r) ∧
      ∀ᵐ z ∂J.condKernel ν, z.2.val 0 = ν := by
  let A (i : Sheet .all) := (cell i).rectangle (r + startQ i.val) (r + stopQ i.val)
  have ha (i) (p) (hp : p ∈ (A i).carrier) : (r:ℝ) < p.1 :=
    lt_of_le_of_lt (NNReal.coe_le_coe.mpr (show r ≤ r + startQ i.val from le_self_add)) hp.1.1
  have hi : IndepFun (fun w => (path μ X w).val r) (futureWhite W r) P :=
    (white_future_indep W r A ha (x.data.adapted r)).congr
      ((path_agrees x.data).mono fun _ hw => (hw r).symm) (.refl _ _)
  exact (cut_noise (path_meas x.data) (white_future W r).1 r hi).and
    (cut_start (P:=P) (path_meas x.data) (white_future W r).1 r)

theorem marked_cut_marginals {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) (r : ℝ≥0) :
    let J := cutLaw P (path μ X) (futureArray D r) r
    ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = P.map (futureArray D r) ∧
      ∀ᵐ z ∂J.condKernel ν, z.2.val 0 = ν := by
  have hi : IndepFun (fun w => (path μ X w).val r) (futureArray D r) P :=
    (marked_future_indep D r (marked_adapted (b:=b) x r)).congr
      ((path_agrees x.data).mono fun _ hw => (hw r).symm) (.refl _ _)
  exact (cut_noise (path_meas x.data) (futureArray_meas_filtered D r) r hi).and
    (cut_start (P:=P) (path_meas x.data) (futureArray_meas_filtered D r) r)

end Unified.Local16.Strong
