import AuthorGraphs
import Target

namespace ConwaySeventeen

def SupportsColoring (edges : List (Nat × Nat)) : Prop :=
  ∃ c : Nat → Bool, ∀ e ∈ edges, c e.1 ≠ c e.2

def edgePresent (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

def walkTo (edges : List (Nat × Nat)) (last : Nat) : Nat → List Nat → Bool
  | first, [] => first == last
  | first, next :: tail => edgePresent edges first next && walkTo edges last next tail

private theorem walk_flips_by_parity (edges : List (Nat × Nat)) (c : Nat → Bool)
    (proper : ∀ e ∈ edges, c e.1 ≠ c e.2) (last : Nat) (tail : List Nat) (first : Nat)
    (accepted : walkTo edges last first tail = true) :
    c first = if tail.length % 2 = 0 then c last else !c last := by
  induction tail generalizing first with
  | nil =>
    have eq : first = last := by simpa [walkTo] using accepted
    simp [eq]
  | cons next tail ih =>
    simp only [walkTo, Bool.and_eq_true] at accepted
    have adjacent : c first ≠ c next := by
      have edge := accepted.1
      simp only [edgePresent, Bool.or_eq_true, List.contains_iff_mem] at edge
      rcases edge with forward | backward
      · exact proper (first, next) forward
      · exact (proper (next, first) backward).symm
    have hnext := ih next accepted.2
    have swap : c first = !c next := by
      cases h₁ : c first <;> cases h₂ : c next <;> simp [h₁, h₂] at adjacent ⊢
    rw [swap, hnext]
    by_cases even : tail.length % 2 = 0
    · have odd : (tail.length + 1) % 2 ≠ 0 := by omega
      simp [even, odd]
    · have evenSucc : (tail.length + 1) % 2 = 0 := by omega
      simp [even, evenSucc]

theorem nonbipartite_of_odd_closed_walk (edges : List (Nat × Nat)) (tail : List Nat)
    (accepted : walkTo edges 0 0 tail = true) (odd : tail.length % 2 = 1) :
    ¬ SupportsColoring edges := by
  rintro ⟨c, proper⟩
  have impossible := walk_flips_by_parity edges c proper 0 tail 0 accepted
  rw [odd] at impossible
  cases h : c 0 <;> simp [h] at impossible

inductive Witness
  | color (side : List Nat)
  | oddWalk (verticesAfterZero : List Nat)

def checkWitness (edges : List (Nat × Nat)) : Witness → Bool
  | .color side => edges.all (fun (u, v) => side.contains u != side.contains v)
  | .oddWalk path => walkTo edges 0 0 path && path.length % 2 == 1

def isColor : Witness → Bool
  | .color _ => true
  | .oddWalk _ => false

theorem witness_sound (edges : List (Nat × Nat)) (w : Witness)
    (checked : checkWitness edges w = true) :
    SupportsColoring edges ↔ isColor w = true := by
  cases w with
  | color side =>
    simp only [isColor, iff_true]
    refine ⟨side.contains, ?_⟩
    intro e he
    have h := List.all_eq_true.mp checked e he
    simpa using h
  | oddWalk path =>
    simp only [checkWitness, Bool.and_eq_true, beq_iff_eq] at checked
    simp [isColor, nonbipartite_of_odd_closed_walk edges path checked.1 checked.2]

def witnesses : List (String × Witness) := [
  ("wedge_3_15", .oddWalk [1, 2, 0]),
  ("wedge_5_13", .oddWalk [1, 2, 3, 4, 0]),
  ("wedge_6_12", .color [1, 3, 5, 6, 8, 10, 12, 14, 16]),
  ("wedge_7_11", .oddWalk [1, 2, 3, 4, 5, 6, 0]),
  ("wedge_8_10", .color [1, 3, 5, 7, 8, 10, 12, 14, 16]),
  ("wedge_9_9", .oddWalk [1, 2, 3, 4, 5, 6, 7, 8, 0]),
  ("dumbbell_3_3_12", .oddWalk [1, 2, 0]),
  ("dumbbell_3_5_10", .oddWalk [1, 2, 0]),
  ("dumbbell_3_6_9", .oddWalk [1, 2, 0]),
  ("dumbbell_3_7_8", .oddWalk [1, 2, 0]),
  ("dumbbell_3_8_7", .oddWalk [1, 2, 0]),
  ("dumbbell_3_9_6", .oddWalk [1, 2, 0]),
  ("dumbbell_3_10_5", .oddWalk [1, 2, 0]),
  ("dumbbell_3_11_4", .oddWalk [1, 2, 0]),
  ("dumbbell_3_12_3", .oddWalk [1, 2, 0]),
  ("dumbbell_3_13_2", .oddWalk [1, 2, 0]),
  ("dumbbell_3_14_1", .oddWalk [1, 2, 0]),
  ("dumbbell_5_5_8", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_5_6_7", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_5_7_6", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_5_8_5", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_5_9_4", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_5_10_3", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_5_11_2", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_5_12_1", .oddWalk [1, 2, 3, 4, 0]),
  ("dumbbell_6_6_6", .color [1, 3, 5, 6, 8, 10, 12, 14, 16]),
  ("dumbbell_6_7_5", .oddWalk [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 10, 9, 8, 7, 6, 0]),
  ("dumbbell_6_8_4", .color [1, 3, 5, 6, 8, 10, 12, 14, 16]),
  ("dumbbell_6_9_3", .oddWalk [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 8, 7, 6, 0]),
  ("dumbbell_6_10_2", .color [1, 3, 5, 6, 8, 10, 12, 14, 16]),
  ("dumbbell_6_11_1", .oddWalk [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 6, 0]),
  ("dumbbell_7_7_4", .oddWalk [1, 2, 3, 4, 5, 6, 0]),
  ("dumbbell_7_8_3", .oddWalk [1, 2, 3, 4, 5, 6, 0]),
  ("dumbbell_7_9_2", .oddWalk [1, 2, 3, 4, 5, 6, 0]),
  ("dumbbell_7_10_1", .oddWalk [1, 2, 3, 4, 5, 6, 0]),
  ("dumbbell_8_8_2", .color [1, 3, 5, 7, 8, 10, 12, 14, 16]),
  ("dumbbell_8_9_1", .oddWalk [8, 9, 10, 11, 12, 13, 14, 15, 16, 8, 0]),
  ("theta_1_2_15", .oddWalk [1, 2, 0]),
  ("theta_1_4_13", .oddWalk [1, 4, 3, 2, 0]),
  ("theta_1_5_12", .oddWalk [1, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 0]),
  ("theta_1_6_11", .oddWalk [1, 6, 5, 4, 3, 2, 0]),
  ("theta_1_7_10", .oddWalk [1, 16, 15, 14, 13, 12, 11, 10, 9, 8, 0]),
  ("theta_1_8_9", .oddWalk [1, 8, 7, 6, 5, 4, 3, 2, 0]),
  ("theta_2_3_13", .oddWalk [2, 1, 4, 3, 0]),
  ("theta_2_4_12", .color [2, 3, 5, 6, 8, 10, 12, 14, 16]),
  ("theta_2_5_11", .oddWalk [2, 1, 6, 5, 4, 3, 0]),
  ("theta_2_6_10", .color [2, 3, 5, 7, 8, 10, 12, 14, 16]),
  ("theta_2_7_9", .oddWalk [2, 1, 8, 7, 6, 5, 4, 3, 0]),
  ("theta_2_8_8", .color [2, 3, 5, 7, 9, 10, 12, 14, 16]),
  ("theta_3_3_12", .oddWalk [2, 3, 1, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 0]),
  ("theta_3_4_11", .oddWalk [2, 3, 1, 6, 5, 4, 0]),
  ("theta_3_5_10", .oddWalk [2, 3, 1, 16, 15, 14, 13, 12, 11, 10, 9, 8, 0]),
  ("theta_3_6_9", .oddWalk [2, 3, 1, 8, 7, 6, 5, 4, 0]),
  ("theta_3_7_8", .oddWalk [2, 3, 1, 16, 15, 14, 13, 12, 11, 10, 0]),
  ("theta_4_4_10", .color [2, 4, 5, 7, 8, 10, 12, 14, 16]),
  ("theta_4_5_9", .oddWalk [2, 3, 4, 1, 8, 7, 6, 5, 0]),
  ("theta_4_6_8", .color [2, 4, 5, 7, 9, 10, 12, 14, 16]),
  ("theta_4_7_7", .oddWalk [2, 3, 4, 1, 10, 9, 8, 7, 6, 5, 0]),
  ("theta_5_5_8", .oddWalk [2, 3, 4, 5, 1, 16, 15, 14, 13, 12, 11, 10, 0]),
  ("theta_5_6_7", .oddWalk [2, 3, 4, 5, 1, 10, 9, 8, 7, 6, 0]),
  ("theta_6_6_6", .color [2, 4, 6, 7, 9, 11, 12, 14, 16])
]

def checkedCases : Bool :=
  List.all ((Thrackle.cases 17).zip witnesses) fun (candidate, witness) =>
    candidate.1 == witness.1 && checkWitness candidate.2.2.1.toList witness.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem author_cases_have_checked_witnesses :
    (Thrackle.cases 17).length = witnesses.length ∧ checkedCases = true := by
  decide

theorem bipartite_names :
    (witnesses.filter fun w => isColor w.2).map Prod.fst =
      ["wedge_6_12", "wedge_8_10", "dumbbell_6_6_6", "dumbbell_6_8_4",
       "dumbbell_6_10_2", "dumbbell_8_8_2", "theta_2_4_12", "theta_2_6_10",
       "theta_2_8_8", "theta_4_4_10", "theta_4_6_8", "theta_6_6_6"] := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem author_case_coloring_iff {index : Nat} (valid : index < (Thrackle.cases 17).length) :
    let candidate := (Thrackle.cases 17)[index]
    let witness := witnesses[index]'(author_cases_have_checked_witnesses.1 ▸ valid)
    candidate.1 = witness.1 ∧
      (SupportsColoring candidate.2.2.1.toList ↔ isColor witness.2 = true) := by
  have pairIndex : index < ((Thrackle.cases 17).zip witnesses).length := by
    simpa only [List.length_zip, ← author_cases_have_checked_witnesses.1, min_self] using valid
  have member := List.getElem_mem (l := (Thrackle.cases 17).zip witnesses) pairIndex
  rw [List.getElem_zip] at member
  have checked := List.all_eq_true.mp author_cases_have_checked_witnesses.2 _ member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  exact ⟨checked.1, witness_sound _ _ checked.2⟩

end ConwaySeventeen

#print axioms ConwaySeventeen.witness_sound
#print axioms ConwaySeventeen.author_cases_have_checked_witnesses
#print axioms ConwaySeventeen.bipartite_names
#print axioms ConwaySeventeen.author_case_coloring_iff
