import Unified.ManyLog.Many

/-! log-gain-proof. Uniformity in all physical input spaces at a given
universe, all starts, all positive regularization offsets and all intervals.
The diagonal is the accepted ordinary G23 theorem. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open G23.Sampling Unified.Local16 Unified.Local17.Physical
universe u₁ v
variable {α γ : ℝ}

def cap (n : ℕ) : ℝ := (n:ℝ)+3
def level (n : ℕ) : ℝ := rate n / 2

theorem cap_gt (n : ℕ) : 2 < cap n := by
  unfold cap
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem level_mem (n : ℕ) : level n ∈ Ioo (0:ℝ) 1 := by
  have h : rate n ≤ 1 :=
    (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact ⟨by unfold level rate; positivity,by unfold level; linarith⟩

theorem cap_mono : Monotone cap := by
  intro n m h
  unfold cap
  exact add_le_add (Nat.cast_le.mpr h) le_rfl

theorem cap_lim : Tendsto cap atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop r)] with n hn
  unfold cap
  linarith

def Bad (d : Data α γ) (n : ℕ) (m₀ : ℝ) (p : Pair.{u₁} α γ) :=
  p.Box d.C ∧ m₀ ≤ p.m ∧ p.m ≤ level n ∧ p.gain (cap n) < d.G

/-- Negate *after* fixing K and z. In particular m₀ depends only on n,
while p still ranges over arbitrarily small regularizations at that n. -/
theorem counterfamilies (d : Data α γ) (hn : ¬ LogGain.{u₁} α γ d.C d.G) (n : ℕ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ level n ∧
      ∀ δ R : ℝ, 0 < δ → 0 < R → ∃ p : Pair.{u₁} α γ,
        Within δ R p.coef.ξ p.coef.A ∧ Bad d n m₀ p := by
  by_contra hf
  apply hn
  refine ⟨cap n,level n,cap_gt n,(level_mem n).1,(level_mem n).2,?_⟩
  intro m₀ hm hle
  by_contra hh
  apply hf
  refine ⟨m₀,hm,hle,?_⟩
  intro δ R hδ hR
  by_contra empty
  apply hh
  refine ⟨δ,R,hδ,hR,?_⟩
  intro p hw hb hp hp'
  exact le_of_not_gt (fun h => empty ⟨p,hw,hb,hp,hp',h⟩)

/-- One diagonal satisfies every lower and upper list, even if m₀(n)
decreases arbitrarily rapidly. No common positive lower bound is assumed. -/
theorem select_sequence (d : Data α γ) {w : Windows} (e : Errors.{u₁} α γ w)
    (fail : ¬ LogGain.{u₁} α γ d.C d.G) :
    ∃ p : ℕ → Pair.{u₁} α γ, Sampling d p cap ∧
      (∀ N, Small p (e.many d N)) ∧ (∀ i, Small p (e.upper d i)) := by
  choose m₀ pos bound rich using counterfamilies d fail
  let family := fun n => {p : Pair.{u₁} α γ // Bad d n (m₀ n) p}
  let C : ChoiceData family := {
    ξ := fun _ p => p.val.coef.ξ
    active := fun _ p => p.val.coef.A
    mass := fun _ p => p.val.m
    d := m₀
    pos := pos
    lower := fun _ p => p.property.2.1
    rich := by
      intro n δ R hδ hR
      obtain ⟨p,hp,hq⟩ := rich n δ R hδ hR
      exact ⟨⟨p,hq⟩,hp⟩ }
  obtain ⟨a,small,good⟩ := sampling_error_diagonal (e.both d) C
  let p := fun n => (a n).val
  have bad (n) : Bad d n (m₀ n) (p n) := (a n).property
  have all (i) : Small p (e.both d i) := good i
  have rate0 : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have level0 : Tendsto level atTop (𝓝 0) := by
    unfold level
    simpa only [zero_div] using rate0.div_const (2:ℝ)
  refine ⟨p,⟨cap_mono,cap_lim,?_,fun n => (bad n).1,fun n => (bad n).2.2.2,?_,?_⟩,
    fun N => (all N).restrict (fun _ h => List.mem_append.mpr (.inl h)),
    fun i => (all i).restrict (fun _ h => List.mem_append.mpr (.inr h))⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds level0
      (fun n => (p n).m_pos.le) (fun n => (bad n).2.2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rate0
      (fun n => (p n).coef.pos.le) (fun n => (small n).2.1)
  · intro R
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop R)] with n hn
    have hR : R ≤ (n:ℝ)+1 := by linarith
    exact (Icc_subset_Icc (neg_le_neg hR) hR).trans (small n).2.2

def LowEntropy (d : Data α γ) : Prop :=
  ∀ p : ℕ → Pair.{u₁} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p

/-- Exactly the eventual upper consequence needed from L02. For an extended
real limsup tending to zero use upper_of_limsup. -/
def SampleUpper (d : Data α γ) (w : Windows) (e : Errors.{u₁} α γ w) : Prop :=
  ∀ p : ℕ → Pair.{u₁} α γ, ∀ K : ℕ → ℝ, Sampling d p K →
    (∀ᶠ i in atTop, Small p (e.upper d i)) → Upper (w.values d p)

theorem log_gain (d : Data α γ) (w : Windows) (e : Errors.{u₁} α γ w)
    {c : ℝ} (hc : 0 < c) (many : Many d w e c)
    (upper : SampleUpper d w e) (low : LowEntropy.{u₁} d) :
    LogGain.{u₁} α γ d.C d.G := by
  by_contra fail
  obtain ⟨p,hp,hm,hu⟩ := select_sequence d e fail
  exact incompatible (x:=w.values d p) hc
    (many.mono fun N h => h p cap hp (low p cap hp) (hm N))
    (upper p cap hp (Eventually.of_forall hu))

/-- The same window and the same observation constants feed both estimates. -/
def Connected (d : Data α γ) : Prop :=
  ∃ w : Windows, ∃ e : Errors.{u₁} α γ w, ∃ cA cF : ℝ, 0 < cA ∧ 0 < cF ∧
    Localized d w e cA ∧ First d w e cF ∧ Restarted.{u₁} d w ∧
    (Many d w e (w.second*cF*cA) → SampleUpper d w e)

theorem assembled (d : Data α γ) (connected : Connected.{u₁} d)
    (low : LowEntropy.{u₁} d) : LogGain.{u₁} α γ d.C d.G := by
  obtain ⟨w,e,cA,cF,ha,hf,anc,fst,r,up⟩ := connected
  have many := many_fixed d w e hf anc fst r
  exact log_gain d w e (mul_pos (mul_pos w.second_pos hf) ha) many (up many) low

/-- L22-facing quantifiers. The implication on the left is the explicit
outstanding upstream proof obligation, not an extra premise on a start. -/
theorem full_range
    (source : ∀ d : Data α γ, Return.{v} α γ d.ρ →
      Connected.{u₁} d ∧ LowEntropy.{u₁} d)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    {ρ σ b : ℝ} (hr : 0 < ρ) (hr' : ρ < 1/2) (spec : Return.{v} α γ ρ)
    (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G) :
    LogGain.{u₁} α γ C G := by
  let d : Data α γ := ⟨ρ,σ,b,C,G,⟨ha,ha',hg,hg'⟩,hr,hr',hk,
    hs,hs',room₃,hb,room₁,room₂,hC,hG⟩
  obtain ⟨connected,low⟩ := source d spec
  exact assembled d connected low

end Unified.ManyLog
