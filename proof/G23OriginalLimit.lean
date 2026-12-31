import G23FixedProjection
import N4DriverLimit

/-! Unlike the finite-layer theorems, here the n-th equation is
driven by the *full* W_n or N_n. Reuse the conditional extension and
the completed joint filtration of Group 17. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 800000

open Group17.Noise
open SHEClosed.Actual (LocalField)
open SHEClosed.Actual.PathSpace (display path_meas field_known)
open SHEClosed.Actual.Limit (start)

variable {a γ : ℝ} {b : Regular a} {μ : State} {ν : ℕ → State}
    {D : Type} [MeasurableSpace D] [TopologicalSpace D] [BorelSpace D] [PolishSpace D]
    {r : ℕ → Run.{u} D}

def Run.vec (q : Run D) (ω : q.S.Ω) : Vec 1 := fun _ => q.field ω

theorem vec_past {q : Run.{u} D} (hq : q.input b γ μ) (t : ℝ≥0) :
    Measurable[q.S.ℱ t] (view 1 t ∘ q.vec) := by
  have hv := Group02.RegDensity.pred hq.choose_spec
  have hr := Group02.RegDensity.represented hq.choose_spec
  apply @Measurable.of_eval q.S.Ω (Fin 1) (fun _ => SeqR) (q.S.ℱ t) _
  intro j
  apply @Measurable.of_eval q.S.Ω Obs (fun _ => ℝ) (q.S.ℱ t) _
  rintro ⟨i,c⟩
  by_cases hz : 2 ≤ c.1 ∧ start i c ≤ t
  · simp only [Function.comp_apply,view,pastField,ite_eq_left hz]
    exact (field_known hv hr hz.1 i).mono (q.S.ℱ.mono hz.2) le_rfl
  · simp only [Function.comp_apply,view,pastField,ite_eq_right hz]
    exact measurable_const

theorem attach (h : Tendsto ν atTop (𝓝 μ)) (hs : ∀ n, (r n).input b γ (ν n))
    (comm : ∀ n, (r n).S.P.map (r n).A = (r 0).S.P.map (r 0).A) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure ((r 0).S.Ω × Vec 1)), StrictMono φ ∧
      MeasurePreserving (old q) (Group17.Noise.law q) (r 0).S.P ∧
      TendstoInDistribution (fun n ω => ((r (φ n)).A ω,(r (φ n)).vec ω)) atTop
        (fun ω => ((r 0).A (old q ω),fields q ω)) (fun n => (r (φ n)).S.P)
        (Group17.Noise.law q) := by
  have ha : TendstoInDistribution (fun n => (r n).A) atTop (r 0).A
      (fun n => (r n).S.P) (r 0).S.P := by
    refine ⟨fun n => (r n).meas.aemeasurable,(r 0).meas.aemeasurable,?_⟩
    have hconst : Tendsto (fun _ : ℕ => ((r 0).S.P.map (r 0).A).toProbabilityMeasure)
        atTop (𝓝 ((r 0).S.P.map (r 0).A).toProbabilityMeasure) := tendsto_const_nhds
    have heq (n : ℕ) :
        ((r 0).S.P.map (r 0).A).toProbabilityMeasure =
        ((r n).S.P.map (r n).A).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (comm n).symm
    exact hconst.congr' (Eventually.of_forall heq)
  unfold Run.input at hs
  choose d hd using hs
  have ht := Group02.RegDensity.tight_paths (Ω := fun n => (r n).S.Ω)
    (P := fun n => (r n).S.P) (F := fun n => (r n).S.ℱ) (d := d) (c := fun _ => b.val)
    (Z := fun n => (r n).X) (u := fun n => (r n).u) h hd
  exact Group17.Noise.joint_extension (Z := fun n => (r n).vec) (r 0).meas (fun n => (r n).meas)
    (fun n => measurable_pi_iff.mpr fun _ => path_meas
      (Group02.RegDensity.pred (hd n)) (Group02.RegDensity.represented (hd n)))
    (tight_countable fun _ => ht) ha (tight_of_distribution ha)

def GoodField (q : Run.{u} D) :=
  Paths.PredictableField q.S.ℱ.predictable q.u ∧ LocalField q.S.P q.u

def OnWhite (q : Run.{u} WhiteData) :=
  GoodField q ∧ ∃ W : WhiteNoise q.S.P q.S.ℱ, q.A = whiteRecord W

def OnMarked (α : Stable.Index) (q : Run.{u} MarkedData) :=
  GoodField q ∧ ∃ J : Stable.MarkedPRM α q.S.P q.S.ℱ, q.A = fullArray J .all

def Extensions (sol : State → Run.{u} D → Prop) (live : Run.{u} D → Prop) :=
  ∀ {μ : State} {ν : ℕ → State} {r : ℕ → Run.{u} D}, Tendsto ν atTop (𝓝 μ) →
    (∀ n, sol (ν n) (r n)) →
    ∃ (φ : ℕ → ℕ) (q : Run.{u} D), StrictMono φ ∧ live q ∧ JointRaw (r ∘ φ) q

def FieldEquation (sol : State → Run.{u} D → Prop) (live : Run.{u} D → Prop) :=
  ∀ {μ : State} {ν : ℕ → State} {r : ℕ → Run.{u} D} {q : Run.{u} D}, Tendsto ν atTop (𝓝 μ) →
    (∀ n, sol (ν n) (r n)) → live q → JointRaw r q →
    ∃ X : Paths.Process q.S.Ω, sol μ {q with X := X}

theorem close_of_extension {sol : State → Run.{u} D → Prop} {live : Run.{u} D → Prop}
    (extend : Extensions sol live) (solve : FieldEquation sol live) : RawClosed sol := by
  intro μ ν r h hn ρ hρ _
  obtain ⟨φ,q,hφ,hl,hr⟩ := extend h hn
  obtain ⟨X,hX⟩ := solve (h.comp hφ.tendsto_atTop) (fun n => hn (φ n)) hl hr
  refine ⟨{q with X := X},hX,?_⟩
  unfold JointRaw at hr
  unfold RawLimit at hρ
  have he := congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique hr.tendsto (hρ.tendsto.comp hφ.tendsto_atTop))
  change q.S.P.map q.raw = (ρ : Measure (Raw D)).map id at he
  rw [Measure.map_id] at he
  exact he

section
variable {S : G23.JointLaw.Space.{u}}

theorem white_past (W : WhiteNoise S.P S.ℱ) (s : ℚ) (hs : 0 ≤ s) :
    Measurable[S.ℱ (s:ℝ).toNNReal] (whiteArray W (.past s)) := by
  apply @Measurable.of_eval S.Ω (Sheet (.past s)) (fun _ => ℝ) (S.ℱ (s:ℝ).toNNReal) _
  intro i
  refine (W.past _ (planeBox i) ?_).const_mul _
  intro p hp
  have hp' : p.1.toNNReal ∈ Ioc (startQ i.val) (stopQ i.val) :=
    ⟨NNReal.coe_lt_coe.mp ((hp.1.1).trans_le (Real.le_coe_toNNReal _)),
      Real.toNNReal_le_iff_le_coe.mpr hp.1.2⟩
  have he : (p.1.toNNReal : ℝ) ≤ (s:ℝ) := i.property.2.2.2 hp'
  exact (Real.le_coe_toNNReal _).trans (he.trans (Real.le_coe_toNNReal _))

theorem white_future_meas (W : WhiteNoise S.P S.ℱ) (s : ℚ) (hs : 0 ≤ s) :
    Measurable[futureNoise W.value (s:ℝ).toNNReal] (whiteArray W (.future s)) := by
  apply @Measurable.of_eval S.Ω (Sheet (.future s)) (fun _ => ℝ)
    (futureNoise W.value (s:ℝ).toNNReal) _
  intro i
  have hu : ∀ p ∈ (planeBox i).carrier, ((s:ℝ).toNNReal:ℝ) < p.1 := by
    intro p hp
    have hp' : p.1.toNNReal ∈ Ioc (startQ i.val) (stopQ i.val) :=
      ⟨NNReal.coe_lt_coe.mp ((hp.1.1).trans_le (Real.le_coe_toNNReal _)),
        Real.toNNReal_le_iff_le_coe.mpr hp.1.2⟩
    have he : (s:ℝ) < (p.1.toNNReal : ℝ) := i.property.2.2.2 hp'
    rw [Real.coe_toNNReal _ (by exact_mod_cast hs)]
    rwa [Real.coe_toNNReal _ ((startQ i.val).coe_nonneg.trans hp.1.1.le)] at he
  exact (Measurable.of_comap_le (show MeasurableSpace.comap (W.value (planeBox i))
    inferInstance ≤ futureNoise W.value (s:ℝ).toNNReal from
      le_iSup_of_le ⟨planeBox i,hu⟩ le_rfl)).const_mul _
end

def forgetVec (z : D × Vec 1) : Raw D := (z.2 0,z.1)

theorem forgetVec_cont : Continuous (forgetVec (D := D)) :=
  ((continuous_apply 0).comp continuous_snd).prodMk continuous_fst

/-- Extend at the first original white-noise space, using the full rational
record, then pass each rational-cut independence identity to the new law. -/
theorem white_extension (b : Regular 2) (γ : ℝ) : Extensions (White.{u} b γ) OnWhite := by
  intro μ ν r h hs
  have hin n := white_input (hs n)
  choose W hW using fun n => (hs n).2
  obtain ⟨φ,q,hφ,hy,hl⟩ := attach h hin (fun n => white_common (hs n) (hs 0))
  have hi : WhiteCuts (W 0) (Group17.Noise.law q) (fields q) (old q) := by
    intro s hs'
    have hf : Continuous (atCut 1 (s:ℝ).toNNReal (whiteProj (.past s))) :=
      (continuous_pi fun i => (pastField_cont _).comp
        ((continuous_apply i).comp continuous_snd)).prodMk
        ((cont_white (.past s)).comp continuous_fst)
    have he (n : ℕ) (c : Side) : whiteProj c ∘ (r n).A = whiteArray (W n) c := by
      rw [(hW n).2]
      rfl
    have hc := pass_factor hf ((cont_white (.future s)).comp continuous_fst) hl (by
      intro n
      have hp : Measurable[(r (φ n)).S.ℱ (s:ℝ).toNNReal]
          (whiteProj (.past s) ∘ (r (φ n)).A) := by
        rw [he]; exact white_past (W (φ n)) s hs'
      have hu : Measurable[futureNoise (W (φ n)).value (s:ℝ).toNNReal]
          (whiteProj (.future s) ∘ (r (φ n)).A) := by
        rw [he]; exact white_future_meas (W (φ n)) s hs'
      exact indep_of_indep_of_le ((W (φ n)).future _)
        ((vec_past (hin (φ n)) _).prodMk hp).comap_le hu.comap_le)
    rw [(hW 0).2] at hc
    exact hc
  let J := whiteFil (W 0) hy (fields_meas q)
  let V := Group17.Noise.liftedWhite (W 0) hy (fields_meas q) hi
  let S : G23.JointLaw.Space.{u} := {Ω := Lift q, P := Group17.Noise.law q, ℱ := J}
  let v := display (coord (fields q) 0)
  let l : Run.{u} WhiteData := ⟨S,fun _ _ => 0,v,whiteRecord V,white_meas V⟩
  have hr : Represents (Group17.Noise.law q) (fields q) J := Group17.Noise.represents _ _
  refine ⟨φ,l,hφ,⟨⟨(hr 0).1,(hr 0).2.2.1⟩,V,rfl⟩,?_⟩
  have hpath : l.field = coord (fields q) 0 := (hr 0).2.1
  have harray : l.A = (r 0).A ∘ old q := by rw [(hW 0).2]; rfl
  have hraw : l.raw = forgetVec ∘ (fun ω => ((r 0).A (old q ω),fields q ω)) := by
    funext ω
    rw [Run.raw,hpath,harray]
    rfl
  unfold JointRaw
  rw [hraw]
  exact hl.continuous_comp forgetVec_cont

/-- All rational counts and compensated boxes stay attached to the lifted
point measure. The equality for boxes holds on a common conull event. -/
theorem marked_extension {α : Stable.Index} (b : Regular α.val) (γ : ℝ) :
    Extensions (Marked.{u} α b γ) (OnMarked α) := by
  intro μ ν r h hs
  have hin n := marked_input (hs n)
  choose B hB using fun n => (hs n).2
  obtain ⟨φ,q,hφ,hy,hl⟩ := attach h hin (fun n => marked_common (hs n) (hs 0))
  have hi : MarkCuts (B 0) (Group17.Noise.law q) (fields q) (old q) := by
    intro s hs'
    have he (n : ℕ) (c : Side) :
        Measurable[evaluations (B n) c] (Group17.StableArray.project c ∘ (r n).A) := by
      rw [(hB n).2,project_fullArray]
      exact fullArray_meas_eval (B n) c
    have hc := Group17.Noise.cut_from_driver (A := fun n => (r (φ n)).A) (Z := fun n => (r (φ n)).vec)
      (Y := (r 0).A ∘ old q) (X := fields q)
      (fun n => B (φ n)) s hs' (cont_proj (.past s)) (cont_proj (.future s))
      (fun n => vec_past (hin (φ n)) _) (fun n => he (φ n) (.past s))
      (fun n => he (φ n) (.future s)) hl
    rw [(hB 0).2] at hc
    exact hc
  let J := markFil (B 0) hy (fields_meas q)
  let V := Group17.Noise.liftedPRM (B 0) hy (fields_meas q) hi
  let S : G23.JointLaw.Space.{u} := {Ω := Lift q, P := Group17.Noise.law q, ℱ := J}
  let v := display (coord (fields q) 0)
  let l : Run.{u} MarkedData := ⟨S,fun _ _ => 0,v,fullArray V .all,fullArray_meas_filtered V .all⟩
  have hr : Represents (Group17.Noise.law q) (fields q) J := Group17.Noise.represents _ _
  refine ⟨φ,l,hφ,⟨⟨(hr 0).1,(hr 0).2.2.1⟩,V,rfl⟩,?_⟩
  have hpath : l.field = coord (fields q) 0 := (hr 0).2.1
  have harray : (r 0).A ∘ old q =ᵐ[Group17.Noise.law q] l.A := by
    rw [(hB 0).2]
    exact Group17.Noise.exact_full (B 0) hy (fields_meas q) hi .all
  unfold JointRaw
  refine (hl.continuous_comp forgetVec_cont).congr (fun _ => .refl _ _) ?_
  filter_upwards [harray] with ω hw
  exact Prod.ext (congrFun hpath.symm ω) hw

theorem white_fixed_of_field (b : Regular 2) (γ : ℝ)
    (he : FieldEquation (White.{u} b γ) OnWhite) :
    FixedLimit (WhiteLaw.{u} b γ) :=
  white_fixed b γ (close_of_extension (white_extension b γ) he)

theorem marked_fixed_of_field {α : Stable.Index} (b : Regular α.val) (γ : ℝ)
    (he : FieldEquation (Marked.{u} α b γ) (OnMarked α)) :
    FixedLimit (MarkedLaw.{u} (α := α) b γ) :=
  marked_fixed b γ (close_of_extension (marked_extension b γ) he)

end G23.FixedProjection
end
#check @G23.FixedProjection.white_extension
#check @G23.FixedProjection.marked_extension
#check @G23.FixedProjection.white_fixed_of_field
#check @G23.FixedProjection.marked_fixed_of_field
#print axioms G23.FixedProjection.white_extension
#print axioms G23.FixedProjection.marked_extension
#print axioms G23.FixedProjection.white_fixed_of_field
#print axioms G23.FixedProjection.marked_fixed_of_field

/-! Recover the weak equation at the fixed scheme using the original
integrals on both sides. Rational primitive tests precede path recovery. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 800000

open scoped CompactlySupported
open Unified.Mild (Test Good weak_current_pair)
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (LocalField Averaged Tests second flat flat_good realized_tests
    realized_white stable_limit_ramps gaussian_recovery stable_recovery rampAt ramp_agrees
    ramp_good horizon_ibp residual_int residual_cont)
open SHEClosed.Actual.Limit
open SHEClosed.Actual.PathSpace (coords limit_rep)

variable {a γ : ℝ} {b : Regular a} {μ : State} {ν : ℕ → State}
    {D : Type} [MeasurableSpace D] [TopologicalSpace D] [BorelSpace D] [PolishSpace D]
    {r : ℕ → Run.{u} D} {l : Run.{u} D}

abbrev NoiseOf (q : Run.{u} D) := ℝ≥0 → Test → q.S.Ω → ℝ
abbrev readD := SHEClosed.Actual.PathSpace.read

theorem input_good {q : Run.{u} D} (hi : q.input b γ μ) : GoodField q := by
  have hv := Group02.RegDensity.pred hi.choose_spec
  exact ⟨hv,represented_local coords (Group02.RegDensity.represented hi.choose_spec) hv⟩

/-- For a smooth compact test, the current process may be replaced by
the density only for almost every time. No fixed-time density is assumed. -/
theorem initial_average {q : Run.{u} D} (hi : q.input b γ μ) {H : NoiseOf q}
    (he : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂q.S.P, ∀ t : ℝ≥0,
      Gaussian.pair (q.X t ω) f = Gaussian.pair μ f +
        1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift q.X f ω s) +
        H t (flat f.toBoundedContinuousFunction) ω) : Averaged q.S.P μ q.u H := by
  intro f hf
  filter_upwards [he f hf,ae_all_iff.mpr (fun n : ℕ =>
    weak_current_pair (weak_data hi) n)] with ω hw hp
  have hc (g : ℝ → ℝ) : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      Gaussian.pair (q.X s.toNNReal ω) g = ∫ y, (q.u s.toNNReal ω y : ℝ) * g y := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
      (ae_restrict_iff' measurableSet_Ioc).mp (hp n))] with s hs hs'
    obtain ⟨n,hn⟩ := exists_nat_gt s
    rw [hs n ⟨hs',by simpa using hn.le⟩ g]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  filter_upwards [hc f,ae_restrict_mem measurableSet_Ioi] with t h1 ht
  have h2 := hw t.toNNReal
  rw [Real.coe_toNNReal _ (mem_Ioi.mp ht).le] at h2
  rw [← h1,h2]
  have hlap : Gaussian.drift q.X f ω =ᵐ[volume.restrict (Ioc (0:ℝ) t)]
      fun s => ∫ y, (q.u s.toNNReal ω y : ℝ) * deriv (deriv f) y :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hc _)
  rw [integral_congr_ae hlap]
  rfl

theorem read_average {q : Run.{u} D} (hq : GoodField q) {H : NoiseOf q}
    (he : Averaged q.S.P μ q.u H) (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ∀ᵐ ω ∂q.S.P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing readD f.toBoundedContinuousFunction (q.field ω) t =
        (∫ y, f y ∂μ) +
        1/2 * (∫ s in (0:ℝ)..t, pairing readD (second f hf) (q.field ω) s) +
        H t.toNNReal (flat f.toBoundedContinuousFunction) ω := by
  filter_upwards [he f hf,limit_rep hq.1 hq.2] with ω hw hrep
  have eq (g : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing readD g (q.field ω) t = ∫ y, (q.u t.toNNReal ω y : ℝ) * g y := by
    filter_upwards [hrep] with s hs
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    exact congrArg (fun x : ℝ≥0 => (x : ℝ) * g y) hy
  filter_upwards [hw,eq f.toBoundedContinuousFunction,ae_restrict_mem measurableSet_Ioi]
    with t h1 h2 ht
  rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq (second f hf)))]
  exact h1

/-- A realized signal carries the original stochastic integral, with path
and ramp identities derived on that same filtered probability space. -/
def Signal (b : Regular a) (γ : ℝ) (tiles : D → ArrayR)
    (modulus : ℝ → ℝ≥0∞ → ℝ≥0∞) (q : Run.{u} D) (H : NoiseOf q) :=
  GoodField q ∧ Tests q.S.P H ∧
    ∀ (N : ℕ) (g : Test), Good g → Measurable (H N g) ∧
      ∀ ε : ℝ, 0 < ε → ∀ η d : ℝ≥0∞, d ≤ 1 → modulus ε d ≤ η →
        Accurate q.S.P address b.val γ g readD N q.field (tiles ∘ q.A) (H N g)
          (target b.val γ g readD) ε η d

def Small (m : ℝ → ℝ≥0∞ → ℝ≥0∞) := ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
  ∃ d : ℝ≥0∞, 0 < d ∧ d ≤ 1 ∧ m ε d ≤ η

variable {tiles : D → ArrayR} {m : ℝ → ℝ≥0∞ → ℝ≥0∞}
    {Hn : ∀ n, NoiseOf (r n)} {H : NoiseOf l}

/-- Approximate on a common spatial and temporal grid, for the same
bounded deterministic multiplier on both sides. -/
theorem signal_joint (hc : Continuous tiles) (hsmall : Small m) (ha : Admissible a γ)
    (hn : ∀ n, Signal b γ tiles m (r n) (Hn n)) (hl : Signal b γ tiles m l H)
    (hr : JointRaw r l) (N : ℕ) (g : Test) (hg : Good g) :
    TendstoInDistribution (fun n ω => ((r n).field ω,Hn n N g ω)) atTop
      (fun ω => (l.field ω,H N g ω)) (fun n => (r n).S.P) l.S.P := by
  unfold JointRaw at hr
  let := metrizableSpaceMetric (Raw D)
  have hraw : TendstoInDistribution (fun n => (r n).field) atTop l.field
      (fun n => (r n).S.P) l.S.P := by
    have hh := hr.continuous_comp (show Continuous (Prod.fst : Raw D → Density) from continuous_fst)
    exact hh
  have hproj : Continuous (fun z : Raw D × ℝ => (z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  suffices hs : TendstoInDistribution (fun n ω => ((r n).raw ω,Hn n N g ω)) atTop
      (fun ω => (l.raw ω,H N g ω)) (fun n => (r n).S.P) l.S.P from hs.continuous_comp hproj
  apply graph_law hr (fun n => ((hn n).2.2 N g hg).1.aemeasurable)
    (hl.2.2 N g hg).1.aemeasurable
  intro ε he η hη
  obtain ⟨d,hd,h1,hmod⟩ := hsmall ε he η hη
  obtain ⟨K,j,hK⟩ := net (l.S.P.map l.field) b.val ha hg coords N hd hd
  let U := stencil b.val γ g readD N K j
  let bad := {x | d ≤ gap a N (target b.val γ g readD x) (U x)}
  have hclosed : IsClosed bad := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    have hs : Tendsto (fun y => gap a N (U y) (U x)) (𝓝 x) (𝓝 0) :=
      simple_cont b.val ha.pos ha.sub.le ha.lower.le ha.low ha.high hg coords x N K j
    exact (gap_event ha.lower.le (target_cont b.val ha hg coords x N) hs
      (lt_of_not_ge hx)).mono fun _ hy => not_le.mpr hy
  change (l.S.P.map l.field) bad < d at hK
  rw [Measure.map_apply_of_aemeasurable hraw.aemeasurable_limit hclosed.measurableSet] at hK
  have good := eventually_lt_of_limsup_lt ((closed_limsup hraw hclosed).trans_lt hK)
  refine ⟨fun z => proxy address b.val γ g readD N K j (z.1,tiles z.2),
    (proxy_cont address b.val ha hg coords N K j).comp
      (continuous_fst.prodMk (hc.comp continuous_snd)),?_,
    (hl.2.2 N g hg).2 ε he η d h1 hmod K j hK.le⟩
  exact good.mono fun n hb => ((hn n).2.2 N g hg).2 ε he η d h1 hmod K j hb.le

theorem signal_ramps (hc : Continuous tiles) (hsmall : Small m) (ha : Admissible a γ)
    (hn : ∀ n, Signal b γ tiles m (r n) (Hn n)) (hl : Signal b γ tiles m l H)
    (hr : JointRaw r l) (f : ℝ →ᵇ ℝ) :
    RampLaws (fun n => (r n).S.P) l.S.P (fun n => (r n).field) l.field
      (fun n => rampAt (Hn n) f) (rampAt H f) := by
  intro s hs
  obtain ⟨N,hN⟩ := exists_nat_gt (s : ℝ)
  have ht : (s:ℝ) ≤ (↑(N:ℝ≥0):ℝ) := by simpa using hN.le
  have hu := signal_joint hc hsmall ha hn hl hr N _ (ramp_good (s:ℝ).toNNReal f)
  refine hu.congr ?_ ?_
  · intro n
    filter_upwards [ramp_agrees (hn n).2.1 f hs ht] with ω hω
    exact Prod.ext rfl hω
  · filter_upwards [ramp_agrees hl.2.1 f hs ht] with ω hω
    exact Prod.ext rfl hω

theorem signal_average (hc : Continuous tiles) (hsmall : Small m) (ha : Admissible a γ)
    (hn : ∀ n, Signal b γ tiles m (r n) (Hn n)) (hl : Signal b γ tiles m l H)
    (hr : JointRaw r l) (h : Tendsto ν atTop (𝓝 μ))
    (hav : ∀ n, Averaged (r n).S.P (ν n) (r n).u (Hn n)) :
    Averaged l.S.P μ l.u H := by
  intro f hf
  let p := f.toBoundedContinuousFunction
  let g := second f hf
  have ht := hl.2.1
  have he := averaged_identity (fun n => (r n).field) l.field (pairing readD p)
    (pairing readD g) _ _ _ _ (FiniteMeasure.tendsto_integral p h)
    (fun n => read_average (hn n).1 (hav n) f hf)
    (fun s hs => residual_cont coords.toL1Read hs.le p g)
    (ae_of_all _ fun ω n => residual_int coords.toL1Read (Nat.cast_nonneg n) p g (l.field ω))
    (fun n => horizon_ibp (Hn n) (fun t => Hn n t (flat p)) p
      ((hn n).2.1.path p) ((hn n).2.1.zero p) ((hn n).2.1.blocks p))
    (horizon_ibp H (fun t => H t (flat p)) p (ht.path p) (ht.zero p) (ht.blocks p))
    (signal_ramps hc hsmall ha hn hl hr p)
  filter_upwards [he,limit_rep hl.1.1 hl.1.2] with ω hw hrep
  have eq (u : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing readD u (l.field ω) t = ∫ y, (l.u t.toNNReal ω y : ℝ) * u y := by
    filter_upwards [hrep] with s hs
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    exact congrArg (fun x : ℝ≥0 => (x : ℝ) * u y) hy
  filter_upwards [hw,eq p,ae_restrict_mem measurableSet_Ioi] with t h1 h2 ht'
  rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht').le,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))] at h1
  exact h1

def jumpMod (α : Stable.Index) (ε : ℝ) (d : ℝ≥0∞) :=
  modulus ε (BridgeScale.C α * d^α.val + d)

theorem jump_small (α : Stable.Index) : Small (jumpMod α) := by
  intro ε he η hη
  obtain ⟨d,hd,hm⟩ := modulus_small (zero_lt_one.trans α.property.1)
    (BridgeScale.C_lt_top α).ne he hη
  refine ⟨min d 1,lt_min hd zero_lt_one,min_le_right ..,le_trans ?_ hm⟩
  have hb : BridgeScale.C α * (min d 1)^α.val + min d 1 ≤ BridgeScale.C α * d^α.val + d :=
    add_le_add (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (min_le_left ..)
      (zero_lt_one.trans α.property.1).le)) (min_le_left ..)
  unfold jumpMod modulus
  gcongr

theorem white_small' : Small whiteModulus := fun _ he _ hη => white_small he hη

theorem white_signal {b : Regular 2} {q : Run.{u} WhiteData}
    (ha : Admissible 2 γ) (hv : GoodField q) {W : WhiteNoise q.S.P q.S.ℱ}
    (hA : q.A = whiteRecord W) (w : Gaussian.Multiplier W 1 (amplitude b.val γ q.u)) :
    Signal b γ whiteTiles whiteModulus q w.noise := by
  have hr := limit_rep hv.1 hv.2
  have hrec : WhiteRecord W address (whiteTiles ∘ q.A) := by rw [hA]; exact white_recorded W
  refine ⟨hv,SHEClosed.Actual.white_tests w,?_⟩
  intro N g hg
  refine ⟨(w.noise_adapted hg N).mono (q.S.ℱ.le _) le_rfl,?_⟩
  intro ε he η d h1 ht
  exact change_paths b.val γ g coords hr hv.1 (Or.inr ⟨rfl,rfl⟩)
    (white_accurate b.val ha hv.1 w hrec hg N he h1 ht)

def StableSignal {α : Stable.Index} (b : Regular α.val) (γ : ℝ) (q : Run.{u} MarkedData)
    (J : Stable.MarkedPRM α q.S.P q.S.ℱ) (H : NoiseOf q) : Prop :=
  ∀ g, Good g → Stable.Compensated J (Stable.timeMarkField 1 (amplitude b.val γ q.u) g)
    (fun t => H t g) ∧ Adapted q.S.ℱ (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω

theorem marked_signal {α : Stable.Index} {b : Regular α.val} {q : Run.{u} MarkedData}
    (ha : Admissible α.val γ) (hv : GoodField q) {J : Stable.MarkedPRM α q.S.P q.S.ℱ}
    (hA : q.A = fullArray J .all) {H : NoiseOf q} (hH : StableSignal b γ q J H) :
    Signal b γ tileProjection (jumpMod α) q H := by
  have hr := limit_rep hv.1 hv.2
  have hrec : StableRecord J address (tileProjection ∘ q.A) := by rw [hA]; exact marked_recorded J
  have ht : Tests q.S.P H :=
    realized_tests ha.power ha.sub hv.1 hv.2 (b := b.val) (Or.inr ⟨α,J,rfl,hH⟩)
  refine ⟨hv,ht,?_⟩
  intro N g hg
  refine ⟨((hH g hg).2.1 N).mono (q.S.ℱ.le _) le_rfl,?_⟩
  intro ε he η d _ hmod
  have hI := (hH g hg).1
  rw [← lift_eq] at hI
  exact change_paths b.val γ g coords hr hv.1 (Or.inr ⟨rfl,rfl⟩)
    (jump_accurate (measurable_id.max measurable_const) (BridgeScale.C_lt_top α).ne
      (fun x => (BridgeScale.cost_scale α x).le) (stable_array hrec) b.val ha hg hv.1
      (target_borel b.val ha hg hv.1) hI EventuallyEq.rfl he hmod)

theorem white_original {b : Regular 2} {q : Run.{u} WhiteData} (h : White b γ μ q) :
    ∃ H : NoiseOf q, Signal b γ whiteTiles whiteModulus q H ∧ Averaged q.S.P μ q.u H := by
  have hi := white_input h
  have ha := admissible hi
  have hv := input_good hi
  obtain ⟨_,W,hX,hA⟩ := h
  obtain ⟨w,_⟩ := realized_white W b.val ha.power ha.sub hv.1 hv.2
  refine ⟨w.noise,white_signal ha hv hA w,initial_average hi ?_⟩
  intro f hf
  have ht : Gaussian.IsTest f := ⟨hf,f.hasCompactSupport⟩
  obtain ⟨_,k,hk⟩ := hX.choose_spec f ht
  filter_upwards [hk] with ω hw t
  have hg : Good (flat f.toBoundedContinuousFunction) := flat_good f.toBoundedContinuousFunction
  simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
  exact (hw t).2.2.2

theorem marked_original {α : Stable.Index} {b : Regular α.val}
    {q : Run.{u} MarkedData} (h : Marked α b γ μ q) :
    ∃ H : NoiseOf q, Signal b γ tileProjection (jumpMod α) q H ∧ Averaged q.S.P μ q.u H := by
  have hi := marked_input h
  have ha := admissible hi
  have hv := input_good hi
  obtain ⟨_,J,hX,hA⟩ := h
  obtain ⟨I,hI,_⟩ := stable_limit_ramps J b.val ha.power ha.sub hv.1 hv.2
  let H : NoiseOf q := fun t g => I g t
  have hH : StableSignal b γ q J H := hI
  refine ⟨H,marked_signal ha hv hA hH,initial_average hi ?_⟩
  intro f hf
  have ht : Gaussian.IsTest f := ⟨hf,f.hasCompactSupport⟩
  obtain ⟨_,Z,hZ,hk⟩ := hX.choose_spec f ht
  have hu : ∀ᵐ ω ∂q.S.P, ∀ t, Z t ω = H t (flat f.toBoundedContinuousFunction) ω :=
    hZ.unique (hI _ (flat_good f.toBoundedContinuousFunction)).1
  filter_upwards [hk,hu] with ω hw hu t
  rw [← hu t]
  exact (hw t).2.2.2

theorem white_field (b : Regular 2) (γ : ℝ) : FieldEquation (White.{u} b γ) OnWhite := by
  intro μ ν r q h hn hq hr
  obtain ⟨hv,W,hW⟩ := hq
  have ha := admissible (white_input (hn 0))
  obtain ⟨w,_⟩ := realized_white W b.val ha.power ha.sub hv.1 hv.2
  choose Hn hs hav using fun n => white_original (hn n)
  have hs' : Signal b γ whiteTiles whiteModulus q w.noise := white_signal ha hv hW w
  have he := signal_average whiteTiles_cont white_small' ha hs hs' hr h hav
  obtain ⟨X,hX,_,hw⟩ := gaussian_recovery ha.power ha.sub hv.1 hv.2 w he
  exact ⟨X,(hn 0).1,W,⟨hX,hw⟩,hW⟩

theorem marked_field {α : Stable.Index} (b : Regular α.val) (γ : ℝ) :
    FieldEquation (Marked.{u} α b γ) (OnMarked α) := by
  intro μ ν r q h hn hq hr
  obtain ⟨hv,J,hJ⟩ := hq
  have ha := admissible (marked_input (hn 0))
  obtain ⟨I,hI,_⟩ := stable_limit_ramps J b.val ha.power ha.sub hv.1 hv.2
  let H : NoiseOf q := fun t g => I g t
  have hH : StableSignal b γ q J H := hI
  choose Hn hs hav using fun n => marked_original (hn n)
  have he := signal_average markedTiles_cont (jump_small α) ha hs
    (marked_signal ha hv hJ hH) hr h hav
  obtain ⟨X,hX,_,hw⟩ := stable_recovery ha.power ha.sub hv.1 hv.2 hH he
  exact ⟨X,(hn 0).1,J,⟨hX,hw⟩,hJ⟩

theorem white_fixed_limit (b : Regular 2) (γ : ℝ) :
    FixedLimit (WhiteLaw.{u} b γ) := white_fixed_of_field b γ (white_field b γ)

theorem marked_fixed_limit {α : Stable.Index} (b : Regular α.val) (γ : ℝ) :
    FixedLimit (MarkedLaw.{u} (α := α) b γ) := marked_fixed_of_field b γ (marked_field b γ)

/-- The exact fixed-coefficient Borel kernel under the manuscript's
own existence and uniqueness assumptions. -/
theorem white_kernel (b : Regular 2) (γ : ℝ) (Q : State → ProbabilityMeasure (Joint WhiteData))
    (existsQ : ∀ μ, WhiteLaw.{u} b γ μ (Q μ))
    (unique : ∀ μ R, WhiteLaw.{u} b γ μ R → R = Q μ) : IsKernel Q :=
  fixed_coefficient_borel_laws_white b γ (white_fixed_limit b γ) Q existsQ unique

theorem marked_kernel (α : Stable.Index) (b : Regular α.val) (γ : ℝ)
    (Q : State → ProbabilityMeasure (Joint MarkedData))
    (existsQ : ∀ μ, MarkedLaw.{u} (α := α) b γ μ (Q μ))
    (unique : ∀ μ R, MarkedLaw.{u} (α := α) b γ μ R → R = Q μ) : IsKernel Q :=
  fixed_coefficient_borel_laws_marked α b γ (marked_fixed_limit b γ) Q existsQ unique

end G23.FixedProjection
end
#check @G23.FixedProjection.signal_average
#check @G23.FixedProjection.white_fixed_limit
#check @G23.FixedProjection.marked_fixed_limit
#print axioms G23.FixedProjection.signal_average
#print axioms G23.FixedProjection.white_field
#print axioms G23.FixedProjection.marked_field
#print axioms G23.FixedProjection.white_fixed_limit
#print axioms G23.FixedProjection.marked_fixed_limit
#check @G23.FixedProjection.white_kernel
#check @G23.FixedProjection.marked_kernel
#print axioms G23.FixedProjection.white_kernel
#print axioms G23.FixedProjection.marked_kernel
