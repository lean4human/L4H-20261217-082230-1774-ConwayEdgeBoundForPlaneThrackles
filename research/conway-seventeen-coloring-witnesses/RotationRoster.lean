import BipartiteCensus

namespace ConwaySeventeen

/-- Rotation names selected by the parity rules and the dumbbell reflection. -/
def representativeNames : List String :=
  let cycleLengths := (List.range' 3 15).filter fun p => p != 4
  let wedges := cycleLengths.flatMap fun p =>
    let q := 18 - p
    if p ≤ q && cycleLengths.contains q then [s!"wedge_{p}_{q}_rot{p * q % 2}"]
    else []
  let dumbbells := cycleLengths.flatMap fun p =>
    (cycleLengths.filter fun q => p ≤ q && p + q < 18 && p * q % 2 == 0).map
      fun q => s!"dumbbell_{p}_{q}_{18 - p - q}_rot1"
  let thetas := (List.range' 1 17).flatMap fun a =>
    (List.range' (max a 2) (18 - max a 2)).filterMap fun b =>
      let c := 18 - a - b
      if b ≤ c && a + b != 4 && a + c != 4 && b + c != 4
      then some s!"theta_{a}_{b}_{c}_rot{1 - (a * b + b * c + c * a) % 2}"
      else none
  wedges ++ dumbbells ++ thetas

def remainingRotations : List (String × Thrackle.Inst) :=
  (Thrackle.instances 17).filter fun row =>
    representativeNames.contains row.1 && row.1 != "theta_2_8_8_rot1"

private def matchesGraph (name base : String) : Bool :=
  name == base ++ "_rot0" || name == base ++ "_rot1"

private def checkedColor (row : String × Thrackle.Inst) (side : List Nat) : Bool :=
  checkWitness row.2.edges.toList (.color side) &&
    side.length == 9 && decide side.Nodup && side.all (fun v => v < 17) &&
    row.2.rot.all (fun (v, _) => v < 17 && !side.contains v)

private def hasColor (row : String × Thrackle.Inst) : Bool :=
  witnesses.any fun (name, witness) =>
    matchesGraph row.1 name &&
      match witness with
      | .color side => checkedColor row side
      | .oddWalk _ => false

private def hasOddWalk (row : String × Thrackle.Inst) : Bool :=
  witnesses.any fun (name, witness) =>
    matchesGraph row.1 name &&
      match witness with
      | .color _ => false
      | .oddWalk tail => checkWitness row.2.edges.toList (.oddWalk tail)

def bipartiteRotationsAfterSong : List (String × Thrackle.Inst) :=
  remainingRotations.filter hasColor

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem remaining_rotation_count :
    representativeNames.Nodup ∧
      ((Thrackle.instances 17).filter (fun row => representativeNames.contains row.1)
        |>.map Prod.fst) = representativeNames ∧
      representativeNames.contains "theta_2_8_8_rot1" = true ∧
      remainingRotations.length = 48 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bipartite_rotation_names :
    bipartiteRotationsAfterSong.map Prod.fst =
      ["wedge_6_12_rot0", "wedge_8_10_rot0",
       "dumbbell_6_6_6_rot1", "dumbbell_6_8_4_rot1", "dumbbell_6_10_2_rot1",
       "dumbbell_8_8_2_rot1", "theta_2_4_12_rot1", "theta_2_6_10_rot1",
       "theta_4_4_10_rot1", "theta_4_6_8_rot1", "theta_6_6_6_rot1"] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem every_remaining_rotation_checked :
    remainingRotations.all (fun row => hasColor row || hasOddWalk row) = true := by
  decide

theorem nine_vertex_color_of_bipartite_rotation {row : String × Thrackle.Inst}
    (member : row ∈ bipartiteRotationsAfterSong) :
    ∃ side : List Nat, side.length = 9 ∧ side.Nodup ∧ (∀ v ∈ side, v < 17) ∧
      (∀ e ∈ row.2.edges.toList, side.contains e.1 ≠ side.contains e.2) ∧
      (∀ vertexAndRotation ∈ row.2.rot, vertexAndRotation.1 < 17 ∧
        side.contains vertexAndRotation.1 = false) := by
  have yes := (List.mem_filter.mp member).2
  obtain ⟨⟨name, witness⟩, _, h⟩ := List.any_eq_true.mp yes
  cases witness with
  | oddWalk _ => simp at h
  | color side =>
    simp only [checkedColor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true'] at h
    refine ⟨side, h.2.1.1.1.2, h.2.1.1.2, h.2.1.2, ?_, ?_⟩
    · have checked := h.2.1.1.1.1
      intro e he
      simpa [checkWitness] using List.all_eq_true.mp checked e he
    · intro vertexAndRotation hv
      exact h.2.2 vertexAndRotation hv

theorem remaining_rotation_coloring_iff {row : String × Thrackle.Inst}
    (member : row ∈ remainingRotations) :
    SupportsColoring row.2.edges.toList ↔ row ∈ bipartiteRotationsAfterSong := by
  constructor
  · intro coloring
    have h := List.all_eq_true.mp every_remaining_rotation_checked row member
    simp only [Bool.or_eq_true] at h
    rcases h with hasColoring | oddWalk
    · exact List.mem_filter.mpr ⟨member, hasColoring⟩
    · obtain ⟨⟨name, witness⟩, _, h⟩ := List.any_eq_true.mp oddWalk
      cases witness with
      | color _ => simp at h
      | oddWalk tail =>
        simp only [Bool.and_eq_true] at h
        have noColor := (witness_sound _ _ h.2).mp coloring
        simp [isColor] at noColor
  · intro bipartite
    obtain ⟨side, _, _, _, proper, _⟩ := nine_vertex_color_of_bipartite_rotation bipartite
    exact ⟨side.contains, proper⟩

end ConwaySeventeen

#print axioms ConwaySeventeen.remaining_rotation_count
#print axioms ConwaySeventeen.bipartite_rotation_names
#print axioms ConwaySeventeen.nine_vertex_color_of_bipartite_rotation
#print axioms ConwaySeventeen.remaining_rotation_coloring_iff
