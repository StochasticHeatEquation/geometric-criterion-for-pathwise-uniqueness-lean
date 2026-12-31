import Unified.VisitPair.RescaleWindow

/- A single envelope for all tests on a fixed finite grid, with an
arbitrary additional list. The diagonal itself is chosen once for every
grid. The denominator is the mass before any local restart. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open G23.Sampling Local16
open Local17.Physical (powerIndex)

universe w j i
variable {α γ H C₂ c C R B U u : ℝ} {ξ m e : ℕ → ℝ} {A : ℕ → Set ℝ}

def GridBound (qs : List Profile.{j}) (ξ : ℕ → ℝ) (A : ℕ → Set ℝ) (m e : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ e n) ∧ Tendsto (fun n => e n / m n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ q ∈ qs, RequestBound q (ξ n) (A n) (e n)

theorem common_envelope (qs : List Profile.{j})
    (parts : ∀ q ∈ qs, ∃ t, Majorant q ξ A m t) :
    ∃ t, GridBound qs ξ A m t := by
  induction qs with
  | nil =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,Eventually.of_forall (by simp)⟩
    simp
  | cons q qs ih =>
    obtain ⟨s,hs,rs,gs⟩ := parts q List.mem_cons_self
    obtain ⟨t,ht,rt,gt⟩ := ih (fun q' hq' => parts q' (List.mem_cons_of_mem q hq'))
    refine ⟨fun n => s n + t n,fun n => add_nonneg (hs n) (ht n),?_,?_⟩
    · simpa only [add_div,zero_add] using rs.add rt
    · filter_upwards [gs,gt] with n gs' gt'
      intro q' hq' θ y ok
      rcases List.mem_cons.mp hq' with rfl|hq
      · exact (gs' θ y ok).trans (le_add_of_nonneg_right (ht n))
      · exact (gt' q' hq θ y ok).trans (le_add_of_nonneg_left (hs n))

theorem GridBound.part {qs : List Profile.{j}} (bound : GridBound qs ξ A m e)
    {q : Profile.{j}} (h : q ∈ qs) : Majorant q ξ A m e :=
  ⟨bound.1,bound.2.1,bound.2.2.mono (fun _ hn => hn q h)⟩

def gridProfiles (one : FirstWindow.{w} α γ H C₂ c C)
    (two : SecondWindow.{w} α γ H C R B U) (hu : 0 < u) (slots : List Slot)
    (extra : List Profile.{j}) : List Profile.{j} :=
  one.requestOne (powerIndex α γ) u 2 1 hu (by norm_num) zero_lt_one ::
    (slots.map (fun v => two.requestTwo v (powerIndex α γ) u 2 1 hu
      (by norm_num) zero_lt_one) ++ extra)

theorem select_grids (one : FirstWindow.{w} α γ H C₂ c C)
    (two : SecondWindow.{w} α γ H C R B U) {s : ℕ → ℝ} (hs : ∀ p, 0 < s p)
    (slots : ℕ → List Slot) (extra : ℕ → List Profile.{j})
    {D : ℕ → Type i} (data : ChoiceData D) :
    ∃ a : ∀ n, D n,
      (∀ n, Within (rate n) ((n:ℝ)+1) (data.ξ n (a n)) (data.active n (a n))) ∧
      ∀ p, ∃ t, GridBound (gridProfiles one two (hs p) (slots p) (extra p))
        (fun n => data.ξ n (a n)) (fun n => data.active n (a n))
        (fun n => data.mass n (a n)) t := by
  obtain ⟨a,ha,g⟩ := visit_diagonal
    (fun p => gridProfiles one two (hs p) (slots p) (extra p)) data
  exact ⟨a,ha,fun p => common_envelope _ (g p)⟩

variable {one : FirstWindow.{w} α γ H C₂ c C} {two : SecondWindow.{w} α γ H C R B U}
    {hu : 0 < u} {slots : List Slot} {extra : List Profile.{j}}

theorem GridBound.first
    (g : GridBound (gridProfiles one two hu slots extra) ξ A m e) :
    Majorant (FirstWindow.requestOne.{w,j} one (powerIndex α γ) u 2 1 hu
      (by norm_num) zero_lt_one) ξ A m e :=
  g.part List.mem_cons_self

theorem GridBound.others
    (g : GridBound (gridProfiles one two hu slots extra) ξ A m e) :
    GridBound extra ξ A m e := by
  refine ⟨g.1,g.2.1,?_⟩
  filter_upwards [g.2.2] with n hn
  intro q hq
  exact hn q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))

theorem GridBound.physical_rate
    (g : GridBound (gridProfiles one two hu slots extra) ξ A m e) :
    Tendsto (fun n => weight u (powerIndex α γ) * e n / m n) atTop (𝓝 0) := by
  simpa only [mul_div_assoc,mul_zero] using (g.2.1.const_mul (weight u (powerIndex α γ)))

/-- All the original lower starts, additional masses, physical spaces
and pairs are quantified *after* the common eventual threshold. -/
theorem GridBound.second
    (g : GridBound (gridProfiles one two hu slots extra) ξ A m e) (hH : 0 < H) :
    let k := powerIndex α γ
    ∀ᶠ n in atTop, ∀ v ∈ slots,
      ∀ {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [_ip : IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 ms} [_fc : F.IsComplete P] [_fr : F.IsRightContinuous]
        {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
        {μ ν : State} {X Y : Paths.Process Ω} {f f' : Paths.Field Ω} {x : ℝ},
        b.ξ = ξ n → b.A = A n → |x| ≤ 2 →
        SchemePath d b.scheme γ (μ+ν) X f → SchemePath d b.scheme γ μ Y f' →
        heat (H*u) x μ ≤ C*u^k → ν.toMeasure (site u x)ᶜ = 0 → total ν ≤ weight u k →
        B*v.2.val*total ν - weight u k*e n ≤
          secondPhysical P X Y u k x v.1.val R U (v.2.val*weight u k) := by
  intro k
  filter_upwards [g.2.2] with n hn
  intro v hv Ω ms P ip F fc fr d b μ ν X Y f f' x hξ hA hx p q hμ hs hz
  have bind : RequestBound (SecondWindow.requestTwo.{w,j} two v k u 2 1 hu
      (by norm_num) zero_lt_one) b.ξ b.A (e n) := by
    rw [hξ,hA]
    apply hn
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  exact second_physical_request (win:=two) (slot:=v) (hu:=hu) (d:=d) (b:=b)
    (show k = powerIndex α γ from rfl) bind hx p q hH hμ hs hz

end Unified.VisitPair
