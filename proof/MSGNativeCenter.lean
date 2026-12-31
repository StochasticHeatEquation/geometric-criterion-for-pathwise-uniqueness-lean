import MSGNativeReadout

/- Use the uniform in N estimate within L01, before the specialization
   over all grids. We consume Terminals C N p for this N only. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.Native
open Local16 Local16.Ancestor14 Exterior
open Local17.Physical (powerIndex)
open ManyLog (Data Pair Sampling)
open DotTakeover.LocalizedAncestor.Many (oldAt OldCenterInput)
open DotTakeover.JointSampling (pair_box_actual selected_cut_original SelectedAncestorRate
  selected_same_pair_ancestors_poly)
universe w
variable {α γ C : ℝ}
set_option maxHeartbeats 2000000

theorem short_at {b : Strong.Fixed α} {N : ℕ} {e : ℝ}
    (ok : RootAux.Admissible α γ)
    (grid : FixedGrid.SchemeGrid.{w} γ C N b e) (i : ℕ) (hi : i < N-2) (y : ℝ) (hy : |y| ≤ 1) :
    OrdinaryShortPoly.{w} α γ b (Metric.ball y (r N)) (terminalScale (powerIndex α γ+1/2) N)
      (h (i+3)).toNNReal (C*(h (i+3))^(-(powerIndex α γ+1/2))) e := by
  intro Ω ms P pr F cp rc d μ ν X Y u v hY hX
  exact (grid.physical ok i hi y hy hX hY).2

/-- Uniform cutoff and constants. The energy box and terminal loss are
read from the original pair without a new countersequence. -/
theorem old_center (d : Data α γ) (hC : 0 < C) : OldCenterInput.{w} d C := by
  obtain ⟨c,hc,coarse⟩ := coarse_ancestor_actual_poly.{w} d.admissible
    (show (32:ℝ) ≤ 64 by norm_num) d.C_pos.le d.C_pos.le
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,uniform⟩ :=
    ancestors_relative_sequence_poly.{w} d.admissible hC hc
  refine ⟨L,C₃,c₀,zero_lt_one.trans hL,zero_lt_one.trans_le hC₃,hc₀,?_⟩
  filter_upwards [uniform] with N hN p K sp term
  obtain ⟨e,nn,lim,cost⟩ := FixedGrid.scheme_of_terminals d.admissible term
  let ε : ℕ → ℕ → ℝ := fun n _ => e n / (p n).m
  obtain ⟨E,_,hE,applyN⟩ :=
    hN ε (fun n _ => div_nonneg (nn n) (p n).m_pos.le) (fun _ _ => lim)
  intro t ht y hy
  refine ⟨E,hE,?_⟩
  have lo : 1 ≤ t := by linarith [ht.1]
  have lo' : 1 ≤ t.toNNReal := by
    have H := Real.toNNReal_mono lo
    simpa using H
  have hi' : t.toNNReal ≤ 2 := by
    have H := Real.toNNReal_mono (show t ≤ 2 by linarith [ht.2])
    norm_num at H ⊢
    exact H
  have ζ := terminalScale_pos (powerIndex α γ+1/2) N
  filter_upwards [cost,sp.offset.eventually_lt_const ζ,
    sp.exhausts (coarseRadius α γ),sp.mass.eventually_lt_const zero_lt_one]
    with n hcost hξ hA hm
  let z := p n
  let q : FM × FM := (z.base,z.base+z.inc)
  have hp : q.2 = q.1 + z.m.toNNReal • z.π₀ :=
    congrArg (fun ν => z.base+ν) z.inc_eq
  obtain ⟨box,hπ,int,mom⟩ := pair_box_actual d.C_pos.le (sp.boxes n)
  let _ : IsProbabilityMeasure z.π₀.toMeasure := hπ
  have lower := coarse N z.coef hξ.le hA q z.π₀ box hπ int mom
    z.m z.m_pos hm.le hp z.upper z.lower t.toNNReal lo' hi' y hy
  have hinit := initial_measure_eq q z.m z.π₀ hp
  have err (j : ℕ) (_ : j < N-2) : 0 ≤ e n ∧ e n ≤ z.m * ε n j := by
    refine ⟨nn n,?_⟩
    change e n ≤ z.m * (e n/z.m)
    rw [mul_div_cancel₀ _ z.m_pos.ne']
  have out := applyN n (d:=z.input) (b:=z.coef) z.m_pos z.π₀.toMeasure q hinit
    z.upper z.lower t.toNNReal lo' hi' y hy lower (fun _ => e n) err
    (fun i hi => short_at d.admissible hcost i hi y hy)
  exact out.trans_eq (read_sum d.admissible z L C₃ N t y lo)

end Unified.ManySamples.Native
