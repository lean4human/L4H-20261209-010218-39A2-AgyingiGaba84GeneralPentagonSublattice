-- trureturing-ref: 780a0667dd08f5c8c192a3aac162200c3af08b9a
import Target
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

private abbrev Triple := ℝ × ℝ × ℝ

private def InCube (p : Triple) : Prop :=
  (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧ (0 ≤ p.2.2 ∧ p.2.2 ≤ 1)

private def Valid (p : Triple) : Prop := min p.1 p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1

private abbrev Space := {p : Triple // InCube p ∧ Valid p}

private def directedDistance (p q : Triple) : ℝ :=
  max 0 (max (p.1 - q.1) (max (p.2.1 - q.2.1) (p.2.2 - q.2.2)))

private theorem dist_le {p q : Triple} {r : ℝ} :
    directedDistance p q ≤ r ↔
      0 ≤ r ∧ p.1 ≤ q.1 + r ∧ p.2.1 ≤ q.2.1 + r ∧ p.2.2 ≤ q.2.2 + r := by
  simp only [directedDistance, max_le_iff, sub_le_iff_le_add, add_comm]

private theorem dist_zero {p q : Triple} :
    directedDistance p q = 0 ↔ p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2 := by
  rw [le_antisymm_iff, dist_le]
  simp [directedDistance]

/-- Clamp the middle coordinate so that it lies between min(x,z) and x. -/
private def clamp (p : Triple) : Triple :=
  (p.1, min p.1 (max p.2.1 (min p.1 p.2.2)), p.2.2)

private theorem clamp_valid (p : Triple) : Valid (clamp p) :=
  ⟨le_min (min_le_left _ _) (le_max_right _ _), min_le_left _ _⟩

private theorem clamp_in_cube {p : Triple} (h : InCube p) : InCube (clamp p) :=
  ⟨h.1, ⟨le_min h.1.1 (h.2.1.1.trans (le_max_left _ _)),
    (min_le_left _ _).trans h.1.2⟩, h.2.2⟩

private theorem clamp_of_valid {p : Triple} (h : Valid p) : clamp p = p := by
  change (p.1, min p.1 (max p.2.1 (min p.1 p.2.2)), p.2.2) = p
  rw [max_eq_left h.1, min_eq_right h.2]

private theorem clamp_nonexpansive (p q : Triple) : directedDistance (clamp p) (clamp q) ≤ directedDistance p q := by
  obtain ⟨h0, hx, hy, hz⟩ := dist_le.mp (le_refl (directedDistance p q))
  refine dist_le.mpr ⟨h0, hx, ?_, hz⟩
  change min p.1 (max p.2.1 (min p.1 p.2.2)) ≤
    min q.1 (max q.2.1 (min q.1 q.2.2)) + directedDistance p q
  simpa only [min_add_add_right, max_add_add_right] using
    min_le_min hx (max_le_max hy (min_le_min hx hz))

private theorem metric_axioms : AgyingiGabaGeneralN5.BoundedT0 (fun p q : Space => directedDistance p.1 q.1) := by
  refine ⟨fun _ _ => le_max_left _ _, fun _ => dist_zero.mpr ⟨le_rfl, le_rfl, le_rfl⟩,
    ?_, ?_, ⟨1, ?_⟩⟩
  · intro p q z
    obtain ⟨h₁, a₁, b₁, c₁⟩ := dist_le.mp (le_refl (directedDistance p.1 q.1))
    obtain ⟨h₂, a₂, b₂, c₂⟩ := dist_le.mp (le_refl (directedDistance q.1 z.1))
    exact dist_le.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p q hp hq
    obtain ⟨a₁, b₁, c₁⟩ := dist_zero.mp hp
    obtain ⟨a₂, b₂, c₂⟩ := dist_zero.mp hq
    apply Subtype.ext
    exact Prod.ext (le_antisymm a₁ a₂) (Prod.ext (le_antisymm b₁ b₂) (le_antisymm c₁ c₂))
  · intro p q
    obtain ⟨⟨_, hp₁⟩, ⟨_, hp₂⟩, ⟨_, hp₃⟩⟩ := p.2.1
    obtain ⟨⟨hq₁, _⟩, ⟨hq₂, _⟩, ⟨hq₃, _⟩⟩ := q.2.1
    exact dist_le.mpr ⟨by norm_num, by linarith, by linarith, by linarith⟩

/-- A compatible family of intervals in the unit interval has a common point.
Including zero among the candidate lower endpoints covers an empty family. -/
private theorem common_coordinate {P : Type} (S : Set (P × ℝ × ℝ)) (f : P → ℝ)
    (hCube : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (hRadii : ∀ p ∈ S, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hPair : ∀ p ∈ S, ∀ q ∈ S, f p.1 ≤ f q.1 + (p.2.1 + q.2.2)) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
      ∀ p ∈ S, f p.1 ≤ t + p.2.1 ∧ t ≤ f p.1 + p.2.2 := by
  let L : Set ℝ := insert 0 ((fun p : P × ℝ × ℝ => f p.1 - p.2.1) '' S)
  have hL : L.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hUpper : ∀ x ∈ L, x ≤ 1 := by
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · norm_num
    · have := (hCube p.1).2
      have := (hRadii p hp).1
      linarith
  have hB : BddAbove L := ⟨1, hUpper⟩
  refine ⟨sSup L, ⟨le_csSup hB (Set.mem_insert _ _), csSup_le hL hUpper⟩, ?_⟩
  intro p hp
  constructor
  · have h := le_csSup hB (Set.mem_insert_of_mem 0 (Set.mem_image_of_mem _ hp))
    linarith
  · apply csSup_le hL
    rintro x (rfl | ⟨q, hq, rfl⟩)
    · have := (hCube p.1).1
      have := (hRadii p hp).2
      linarith
    · have := hPair q hq p hp
      linarith

private theorem hyperconvex : AgyingiGabaGeneralN5.QHyperconvex (fun p q : Space => directedDistance p.1 q.1) := by
  intro S hRadii hPair
  obtain ⟨x, hx, hxf⟩ := common_coordinate S (fun p => p.1.1) (fun p => p.2.1.1) hRadii
    (fun p hp q hq => (dist_le.mp (hPair p hp q hq)).2.1)
  obtain ⟨y, hy, hyf⟩ := common_coordinate S (fun p => p.1.2.1) (fun p => p.2.1.2.1) hRadii
    (fun p hp q hq => (dist_le.mp (hPair p hp q hq)).2.2.1)
  obtain ⟨z, hz, hzf⟩ := common_coordinate S (fun p => p.1.2.2) (fun p => p.2.1.2.2) hRadii
    (fun p hp q hq => (dist_le.mp (hPair p hp q hq)).2.2.2)
  let t : Triple := (x, y, z)
  refine ⟨⟨clamp t, clamp_in_cube ⟨hx, hy, hz⟩, clamp_valid t⟩, ?_⟩
  intro p hp
  have hForward := (dist_le (p := p.1.1) (q := t)).mpr
    ⟨(hRadii p hp).1, (hxf p hp).1, (hyf p hp).1, (hzf p hp).1⟩
  have hBackward := (dist_le (p := t) (q := p.1.1)).mpr
    ⟨(hRadii p hp).2, (hxf p hp).2, (hyf p hp).2, (hzf p hp).2⟩
  have hf := clamp_nonexpansive p.1.1 t
  have hb := clamp_nonexpansive t p.1.1
  rw [clamp_of_valid p.1.2.2] at hf hb
  exact ⟨hf.trans hForward, hb.trans hBackward⟩

private def coordinates (i : Fin 5) : Triple :=
  if i = 0 then (0, 0, 0)
  else if i = 1 then (1, 0, 0)
  else if i = 2 then (1, 1, 0)
  else if i = 3 then (0, 0, 1)
  else (1, 1, 1)

private def vertex (i : Fin 5) : Space :=
  ⟨coordinates i, by fin_cases i <;> norm_num [coordinates, InCube, Valid]⟩

private theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  have hCoord := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> norm_num [vertex, coordinates] at hCoord <;> rfl

private theorem pentagon : AgyingiGabaGeneralN5.ContainsPentagon (fun p q : Space => directedDistance p.1 q.1) := by
  let : LE Space := ⟨fun p q => directedDistance p.1 q.1 = 0⟩
  change ∃ e : Fin 5 ↪ Space, _
  refine ⟨⟨vertex, vertex_injective⟩, ?_⟩
  change vertex 0 ≤ vertex 1 ∧ vertex 1 ≤ vertex 2 ∧ vertex 2 ≤ vertex 4 ∧
    vertex 0 ≤ vertex 3 ∧ vertex 3 ≤ vertex 4 ∧
    IsGLB ({vertex 1, vertex 3} : Set Space) (vertex 0) ∧
    IsGLB ({vertex 2, vertex 3} : Set Space) (vertex 0) ∧
    IsLUB ({vertex 1, vertex 3} : Set Space) (vertex 4) ∧
    IsLUB ({vertex 2, vertex 3} : Set Space) (vertex 4)
  have order (p q : Space) :
      p ≤ q ↔ p.1.1 ≤ q.1.1 ∧ p.1.2.1 ≤ q.1.2.1 ∧ p.1.2.2 ≤ q.1.2.2 :=
    dist_zero
  simp only [IsGLB, IsGreatest, IsLUB, IsLeast, lowerBounds, upperBounds, Set.mem_ofPred_eq,
    Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, order, vertex, coordinates]
  norm_num [-Subtype.forall, -Prod.forall, -and_imp]
  constructor
  · intro p _ hy hz hx _ _
    exact ⟨hx, hy, hz⟩
  constructor
  · intro p _ _ hz hx hy _
    exact ⟨hx, hy, hz⟩
  constructor
  · intro p hx _ _ _ _ hz
    exact ⟨hx, (le_min hx hz).trans p.2.2.1, hz⟩
  · intro p hx hy _ _ _ hz
    exact ⟨hx, hy, hz⟩

theorem wishpool_solution : wishpool_target_prop :=
  ⟨Space, fun p q => directedDistance p.1 q.1, metric_axioms, hyperconvex, pentagon⟩
