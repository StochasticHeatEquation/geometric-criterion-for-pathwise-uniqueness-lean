import VCPolyRows
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def under (r : ℝ) (n : ℕ) : Prop := (n:ℝ) ≤ r * unit

def rowBd (r : ℝ) (p : Poly) : Prop := ∀ z ∈ p, under r z.natAbs

theorem fold_row (r : ℝ) (p : Poly) (m : ℕ) :
    under r (p.foldl (fun n x => max n x.natAbs) m) ↔ under r m ∧ rowBd r p := by
  induction p generalizing m with
  | nil => simp [rowBd]
  | cons z p ih =>
    rw [List.foldl_cons,ih]
    simp only [under,rowBd,Nat.cast_max,max_le_iff,List.forall_mem_cons,and_assoc]

theorem fold_peak (r : ℝ) (ps : List Poly) (m : ℕ) :
    under r (ps.foldl (fun u p => p.foldl (fun n x => max n x.natAbs) u) m) ↔
    under r m ∧ ∀ p ∈ ps, rowBd r p := by
  induction ps generalizing m with
  | nil => simp
  | cons z ps ih =>
    rw [List.foldl_cons,ih,fold_row,List.forall_mem_cons,and_assoc]

theorem peak_le (ps : List Poly) (r : ℝ) :
    (peak ps : ℝ) / unit ≤ r ↔ 1 ≤ r ∧ ∀ p ∈ ps, rowBd r p := by
  have hu : (0:ℝ) < unit := by exact_mod_cast unit_pos
  rw [div_le_iff₀ hu]
  change under r (peak ps) ↔ _
  rw [peak,fold_peak]
  have h1 : under r unit ↔ 1 ≤ r := by
    rw [under,← div_le_iff₀ hu,div_self hu.ne']
  rw [h1]

theorem Rep.real {p : Poly} {a : Coeff} {v : ℕ → ℝ} (hp : Rep p 20 a)
    (h : ∀ i, (a i : ℝ) = v i) (i : ℕ) :
    (Joint104.Bernstein.get p i : ℝ) / unit = v i := by
  rw [← h i,← hp.val,qcoef]
  push_cast
  rfl

theorem Rep.bounds {p : Poly} {a : Coeff} {v : ℕ → ℝ} (hp : Rep p 20 a)
    (h : ∀ i, (a i : ℝ) = v i) (r : ℝ) :
    rowBd r p ↔ CertLiteral.Bd v r := by
  have hu : (0:ℝ) < unit := by exact_mod_cast unit_pos
  have edge (i : ℕ) (hi : i < p.length) :
      under r (p[i].natAbs) ↔ |v i| ≤ r := by
    have hc : (p[i].natAbs:ℝ) = |(p[i]:ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using
        congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs p[i])
    rw [← hp.real h i,abs_div,abs_of_pos hu,div_le_iff₀ hu,Joint104.Bernstein.get,
      List.getElem?_eq_getElem hi,Option.getD_some,under,hc]
  have hl := hp.len
  constructor
  · intro he i hi
    exact (edge i (by omega)).mp (he _ (List.getElem_mem _))
  · intro he z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    exact (edge i hi).mpr (he i (by omega))

theorem rows_iff {α : Type} (P : α → Prop) (xs : List α) (d : α) :
    (∀ x ∈ xs, P x) ↔ ∀ i, i < xs.length → P (xs[i]?.getD d) := by
  constructor
  · intro h i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem _)
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using h i hi

theorem polys_peak_le (b : Box) {ps : List Poly} (h : polys b.data = some ps) (r : ℝ) :
    (peak ps:ℝ) / unit ≤ r ↔ CertLiteral.M b ≤ r := by
  rw [peak_le,CertLiteral.M_spec,rows_iff (rowBd r) ps [],polys_length b h]
  have ha (k : Fin 9) := (polys_A19 b h k).bounds (Initial9.cast_A19 b k) r
  have hd (k : Fin 9) := (polys_DA19 b h k).bounds (Initial9.cast_DA19 b k) r
  have hj (k : Fin 8) := (polys_J19 b h k).bounds (Initial9.jq_cast b k) r
  constructor
  · rintro ⟨hr,f⟩
    exact ⟨hr,fun k => ⟨(ha k).mp (f _ (by omega)),(hd k).mp (f _ (by omega))⟩,
      fun k => (hj k).mp (f _ (by omega))⟩
  · rintro ⟨hr,f,g⟩
    refine ⟨hr,?_⟩
    intro i hi
    by_cases h₁ : i < 9
    · exact (ha ⟨i,h₁⟩).mpr (f _).1
    by_cases h₂ : i < 18
    · have z := (hd ⟨i-9,by omega⟩).mpr (f _).2
      simpa only [Nat.sub_add_cancel (by omega : 9 ≤ i)] using z
    · have z := (hj ⟨i-18,by omega⟩).mpr (g _)
      simpa only [Nat.sub_add_cancel (by omega : 18 ≤ i)] using z

theorem polys_M (b : Box) {ps : List Poly} (h : polys b.data = some ps) :
    CertLiteral.M b = (peak ps:ℝ) / unit :=
  le_antisymm ((polys_peak_le b h _).mp le_rfl) ((polys_peak_le b h _).mpr le_rfl)

end Old104Bernstein
